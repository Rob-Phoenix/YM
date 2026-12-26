import MassGap

/-!
# `HasFiniteMass` from a nonzero centered trace field

Jaffe–Witten require the mass `m` (the supremum of the gaps) to be finite.
In `MassGap.lean` this is the separate condition `HasFiniteMass`: the
spectral projection of `{p | 0 < time p}` is nonzero.  This file shows that,
for a reconstructed hierarchy passing the trace test, `HasFiniteMass` follows
as soon as the trace field `centeredTrace` is nonzero.

Argument.  If the projection of `{0 < time}` vanishes, positivity of the energy
puts the whole spectral measure at `p = 0`.  Every diagonal measure is then a
point mass at the origin, so `⟨ψ, U(x) ψ⟩ = ‖ψ‖²`, whence `U(x) ψ = ψ` for all
`ψ` and `x`.  Uniqueness of the vacuum makes the Hilbert space one-dimensional.
A centered field (`⟨Ω, φ(f) Ω⟩ = 0`) is then zero, and faithfulness together
with injectivity of `toLabel` forces `centeredTrace = 0`.

Only W0 (spectral representation, positive energy, unique vacuum), the
normalization of the vacuum (W1), `faithful`, `injective` and
`TraceTest.centered` are used; the short-distance condition is not.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills

open MeasureTheory Set Function
open scoped InnerProductSpace

lemma eq_zero_of_mem_forwardCone {p : Spacetime} (hc : p ∈ forwardCone)
    (ht : ¬ 0 < time p) : p = 0 := by
  have hc' : ‖spatial p‖ ≤ time p := hc
  have hs : spatial p = 0 :=
    norm_eq_zero.mp (le_antisymm (hc'.trans (not_lt.mp ht)) (norm_nonneg _))
  have htime : time p = 0 := le_antisymm (not_lt.mp ht) ((norm_nonneg _).trans hc')
  ext i
  induction i using Fin.lastCases with
  | last => exact htime
  | cast j =>
    have := congrArg (fun v : Space => v j) hs
    simpa [spatial] using this

lemma compl_zero_subset :
    ({0}ᶜ : Set Spacetime) ⊆ {p | 0 < time p} ∪ forwardConeᶜ := by
  intro p hp
  by_contra h
  simp only [mem_union, mem_setOf_eq, mem_compl_iff, not_or, not_not] at h
  exact hp (eq_zero_of_mem_forwardCone h.2 h.1)

lemma measurableSet_timePos : MeasurableSet {p : Spacetime | 0 < time p} :=
  measurableSet_lt measurable_const continuous_time.measurable

namespace WightmanTheory

variable {H : HilbertSpace} {Labels : FieldLabels}

/-- Without spectrum above zero, every translation acts trivially. -/
theorem translation_trivial (theory : WightmanTheory H Labels) (h0 : theory.W0)
    (hfm : ¬ theory.HasFiniteMass) (x : Spacetime) (ψ : H.carrier) :
    theory.translations.operator x ψ = ψ := by
  have hE : theory.energyMomentum.projection {p | 0 < time p} = 0 := not_not.mp hfm
  have hnull : theory.energyMomentum.projection ({0}ᶜ) = 0 :=
    theory.energyMomentum.projection_eq_zero_of_subset_union measurableSet_timePos
      measurableSet_forwardCone.compl (measurableSet_singleton 0).compl
      compl_zero_subset hE h0.positiveEnergy
  set μ := theory.energyMomentum.diagonal ψ with hμdef
  have hμ0 : μ ({0}ᶜ) = 0 := by
    have h := theory.energyMomentum.diagonalIdentity
      (measurableSet_singleton (0 : Spacetime)).compl ψ
    rw [hnull, zero_apply, inner_zero_right] at h
    have h' : μ.real ({0}ᶜ) = 0 := by exact_mod_cast h
    exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp h'
  have hae : ∀ᵐ p ∂μ, p = (0 : Spacetime) := by
    rw [ae_iff]
    exact hμ0
  have hchar : charFun μ x = (μ.real univ : ℂ) := by
    rw [charFun_apply, integral_congr_ae (g := fun _ => (1 : ℂ))]
    · simp [integral_const]
    · filter_upwards [hae] with p hp
      simp [hp]
  have huniv := theory.energyMomentum.diagonalIdentity MeasurableSet.univ ψ
  rw [theory.energyMomentum.univ, ContinuousLinearMap.id_apply] at huniv
  have hin : inner ℂ ψ (theory.translations.operator x ψ) = inner ℂ ψ ψ := by
    rw [← h0.spectralRepresentation, ← hμdef, hchar, huniv]
  have hU := theory.translations.unitary x ψ
  have key : ‖theory.translations.operator x ψ - ψ‖ ^ 2 = 0 := by
    rw [@norm_sub_sq ℂ]
    have hre : RCLike.re (inner ℂ (theory.translations.operator x ψ) ψ) = ‖ψ‖ ^ 2 := by
      rw [← inner_conj_symm, hin, RCLike.conj_re]
      exact inner_self_eq_norm_sq ψ
    rw [hre, hU]
    ring
  exact sub_eq_zero.mp (norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp key))

/-- Without spectrum above zero, every state is a multiple of the vacuum. -/
theorem state_eq_smul_vacuum (theory : WightmanTheory H Labels) (h0 : theory.W0)
    (hfm : ¬ theory.HasFiniteMass) (ψ : H.carrier) :
    ∃ c : ℂ, c • theory.fields.vacuum.1 = ψ :=
  h0.uniqueVacuum ψ fun x => theory.translation_trivial h0 hfm x ψ

/-- Without spectrum above zero, a centered field vanishes. -/
theorem field_eq_zero_of_centered (theory : WightmanTheory H Labels)
    (hax : theory.Axioms) (hfm : ¬ theory.HasFiniteMass) (label : Labels.carrier)
    (hc : ∀ f : TestFunction, inner ℂ theory.fields.vacuum.1
      (theory.fields.field label f theory.fields.vacuum).1 = 0)
    (f : TestFunction) : theory.fields.field label f = 0 := by
  have h0 := hax.w0
  have hΩ : ‖theory.fields.vacuum.1‖ = 1 := hax.w1.domain.normalizedVacuum
  have hvac : theory.fields.field label f theory.fields.vacuum = 0 := by
    obtain ⟨c, hcv⟩ := theory.state_eq_smul_vacuum h0 hfm
      (theory.fields.field label f theory.fields.vacuum).1
    have h := hc f
    rw [← hcv, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ] at h
    have hc0 : c = 0 := by simpa using h
    apply Subtype.ext
    rw [← hcv, hc0, zero_smul]
    simp
  refine LinearMap.ext fun s => ?_
  obtain ⟨c, hcs⟩ := theory.state_eq_smul_vacuum h0 hfm s.1
  have hs : s = c • theory.fields.vacuum := Subtype.ext (by simpa using hcs.symm)
  rw [hs, map_smul, hvac, smul_zero, LinearMap.zero_apply]

end WightmanTheory

namespace Hierarchy

variable {g : GaugeGroup} {C : WilsonFamily g}

/-- Without spectrum above zero, the centered trace field must be zero. -/
theorem centeredTrace_eq_zero_of_not_hasFiniteMass (T : Hierarchy C)
    (hR : T.Reconstructed) (hT : T.TraceTest) (hfm : ¬ T.theory.HasFiniteMass) :
    T.centeredTrace = 0 := by
  by_contra hnz
  have hlab : T.toLabel 4 T.centeredTrace ≠ 0 := by
    intro h
    exact hnz ((hR.injective 4) (h.trans (map_zero _).symm))
  obtain ⟨f, hf⟩ := hR.faithful _ hlab
  exact hf (T.theory.field_eq_zero_of_centered hR.axioms hfm _ hT.centered f)

/-- **Finite mass from the trace test.**  A reconstructed hierarchy passing the
trace test with a nonzero trace field has spectrum above zero. -/
theorem hasFiniteMass_of_traceTest (T : Hierarchy C) (hR : T.Reconstructed)
    (hT : T.TraceTest) (hnz : T.centeredTrace ≠ 0) : T.theory.HasFiniteMass := by
  by_contra hfm
  exact hnz (T.centeredTrace_eq_zero_of_not_hasFiniteMass hR hT hfm)

end Hierarchy

end YangMills
