import Construction
import TraceLinear
import SlotGeneric

/-!
# The constructed hierarchy has linear slots, hence finite mass

`hierarchy F Q` (OpenAI submission of 2026-10-28, `HierarchyBridge.lean`) defines
`correlation s v x := S.useAt (spectator F s) x v`, which is the multilinear form
`S.classMoment (spectator F s) (dimensions of v) x` evaluated on the field components of `v`.
So the correlations are linear in the field of each slot (`hierarchy_slotLinear`), and the
theorem `Properties.hasFiniteMass` of `TraceLinear.lean` applies.

`jointExistence_slotLinear_finiteMass` repeats the proof of `YangMills.jointExistence`
(`Solution.lean`) and adds `SlotLinear` and `HasFiniteMass` for the same hierarchy.
-/

set_option autoImplicit false
noncomputable section
namespace YangMills
open YM YM.Spec YM.OPE YM.OPE.Orbits YM.Nonperturbative YM.Boundary

section Slot
variable {g : GaugeGroup} {C : Family g.core} {p : Extraction.Order} {S : Table C.book}
variable (F : Final C p S) (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)

/-- **The constructed correlations are linear in each slot.** -/
theorem hierarchy_slotLinear : (hierarchy F Q).SlotLinear := by
  intro s n a i d x
  exact SlotGeneric.isLinearMap_update (Fd := S.Field)
    (fun e => S.classMoment (YM.OPE.spectator F s) e x) a i d

end Slot

/-- **`JointExistence` with linear slots and finite mass** for the same hierarchy. -/
theorem jointExistence_slotLinear_finiteMass :
    ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ T : Hierarchy C, T.Properties (p ∘ q) ∧ T.SlotLinear ∧ T.theory.HasFiniteMass := by
  intro g hg
  obtain ⟨C,_,_,reg,orders⟩ := YangMills.constructed.{0,0} g hg 1 zero_lt_one
  refine ⟨YangMills.wilsonFamily C,reg,fun p hp => ?_⟩
  let a : YM.Extraction.Order := ⟨.full,⟨p,hp⟩⟩
  obtain ⟨q,S,F,L,Q,M,X,core,_⟩ := orders a
  exact ⟨q.per, q.per.monotone, YangMills.hierarchy F Q, core, hierarchy_slotLinear F Q,
    core.hasFiniteMass (hierarchy_slotLinear F Q)⟩

end YangMills
