import FiniteMass

/-!
# The trace field is nonzero once correlations are linear in each slot

`FiniteMass.lean` derives `HasFiniteMass` from the trace test under the extra
hypothesis `T.centeredTrace ≠ 0`.  The public `Hierarchy` does not require the
correlation functions to depend linearly on the field placed in a slot, so with
the zero field in both slots `traceTwo` is unconstrained and that hypothesis
cannot be derived.

Schwinger functions are multilinear in the inserted fields.  This file states
that requirement as `SlotLinear` and shows:

* `traceTwo_eq_zero` : with a zero trace field, `traceTwo` vanishes identically;
* `centeredTrace_ne_zero` : the short-distance clause of the trace test, whose
  limit `3 dim 𝔤 / π⁴` is positive, then forces `centeredTrace ≠ 0`;
* `hasFiniteMass_of_slotLinear` : a reconstructed hierarchy passing the trace
  test, with linear slots, has finite mass in the sense of Jaffe–Witten.

Only the zero-field case of linearity is used.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills

open Filter
open scoped Topology

namespace Hierarchy

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- Correlations are `ℂ`-linear in the field inserted in any one slot, the other
slots and the points being held fixed. -/
def SlotLinear : Prop :=
  ∀ (s : Option T.Character) {n : ℕ} (a : Fin n → T.Tag) (i : Fin n) (d : ℕ)
    (x : Points n),
    IsLinearMap ℂ (fun v : T.Field d => T.correlation s (Function.update a i (⟨d, v⟩ : T.Tag)) x)

variable {T}

/-- With linear slots and a zero trace field, the two-point trace function vanishes. -/
theorem traceTwo_eq_zero (hL : T.SlotLinear) (h0 : T.centeredTrace = 0) (r : ℝ) :
    T.traceTwo r = 0 := by
  have h := (hL (some T.selected) (fun _ : Fin 2 => (⟨4, 0⟩ : T.Tag)) 0 4 (timePair r)).map_zero
  have hu : Function.update (fun _ : Fin 2 => (⟨4, 0⟩ : T.Tag)) 0 (⟨4, (0 : T.Field 4)⟩ : T.Tag) =
      fun _ : Fin 2 => (⟨4, 0⟩ : T.Tag) :=
    Function.update_eq_self 0 _
  rw [traceTwo, h0]
  calc _ = (fun v : T.Field 4 => T.correlation (some T.selected)
          (Function.update (fun _ : Fin 2 => (⟨4, 0⟩ : T.Tag)) 0 (⟨4, v⟩ : T.Tag))
          (timePair r)) 0 := by simp only [hu]
    _ = 0 := h

/-- **The trace field is nonzero.**  The short-distance limit of the trace test is
positive, which is impossible if `traceTwo` vanishes. -/
theorem centeredTrace_ne_zero (hT : T.TraceTest) (hL : T.SlotLinear) :
    T.centeredTrace ≠ 0 := by
  intro h0
  have hz : (fun r : ℝ => (r ^ 8 * (Real.log r⁻¹) ^ 2) • T.traceTwo r) = fun _ => (0 : ℂ) := by
    funext r
    rw [traceTwo_eq_zero hL h0 r, smul_zero]
  have hlim := hT.shortDistance
  rw [hz] at hlim
  have heq := tendsto_nhds_unique tendsto_const_nhds hlim
  exact hT.amplitudePositive.ne' (Complex.ofReal_eq_zero.mp heq.symm)

/-- **Finite mass from the trace test with linear slots.** -/
theorem hasFiniteMass_of_slotLinear (hR : T.Reconstructed) (hT : T.TraceTest)
    (hL : T.SlotLinear) : T.theory.HasFiniteMass :=
  T.hasFiniteMass_of_traceTest hR hT (centeredTrace_ne_zero hT hL)

/-- In particular every hierarchy with the joint properties and linear slots has
finite mass. -/
theorem Properties.hasFiniteMass {order : ℕ → ℕ} (hP : T.Properties order)
    (hL : T.SlotLinear) : T.theory.HasFiniteMass :=
  hasFiniteMass_of_slotLinear hP.reconstruction hP.nonfree hL

end Hierarchy

end YangMills
