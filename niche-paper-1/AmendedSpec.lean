import OpenAISlot

/-!
# AmendedSpec — the one-field amendment to the Yang–Mills existence specification,
# as a compiled development (statement layer)

Phoenix LLC — Research Team, Track C. Niche paper #1, milestone 1 (2026-12-25).

This file is written against:
* the working group's public specification and accepted submission,
  `github.com/yang-mills-group/YM` @ `319ecd5274241200b27bb5b143a59133fd670ea6`
  (Lean `v4.32.0`, Mathlib rev `81a5d257c8e410db227a6665ed08f64fea08e997`), and
* Ohta's audit code (Zenodo doi:10.5281/zenodo.25511230, Apache-2.0), imported
  here through his `OpenAISlot` file, which itself imports the submission's
  `Construction`, his `TraceLinear` (hence `FiniteMass`, `MassGap`), and
  `SlotGeneric`.

Contents, matching §1 of the team's niche-paper candidate list:

* `Hierarchy.AmendedProperties` — the working group's `Properties` with exactly
  one added field, `slotLinear : T.SlotLinear` (Ohta's `Hierarchy.SlotLinear`).
  The upstream file is NOT modified; the amendment is modelled as an extending
  structure in this file. If the working group adopts the amendment, it is a
  one-field addition inside `ChallengeSpec.lean` on their side.
* Target (i): `Hierarchy.AmendedProperties.hasFiniteMass` — amended
  `Properties` implies `HasFiniteMass`. (Proof: Ohta's
  `Hierarchy.Properties.hasFiniteMass`; complete, but NOT YET COMPILED —
  status CLAIMED/unverified until the CI build and axiom audit land.)
* Target (ii): `amendedJointExistence` — the accepted construction satisfies
  the amended `Properties`, so `AmendedJointExistence` is inhabited.
  (Proof: mechanical repackaging of Ohta's
  `jointExistence_slotLinear_finiteMass`; complete, but NOT YET COMPILED —
  status CLAIMED/unverified.)
* Target (iii): `Hierarchy.BoundaryIntegrable` and
  `Hierarchy.BoundaryClauseAmended` state the secondary amendment (an
  integrability hypothesis on the `boundary` clause only);
  `jointExistence_amended_boundary` states that the accepted construction
  still satisfies the strengthened clause — **proof is `sorry` at this
  milestone** (this is genuinely new work, not assembly: Ohta does not prove
  integrability of the construction's boundary integrands);
  `Hierarchy.Reconstructed.mixture_integrable` states that the `mixture`
  clause needs no such hypothesis — **proof is `sorry` at this milestone**
  (route: `characterContinuity` gives a continuous integrand on the compact
  `Character` space, and `normalized` makes `phaseMeasure` a probability
  measure, so the integrand is integrable).

Nothing in this file is claimed as proved until it compiles with no `sorry`
and the axiom audit (`AuditAmended.lean`) shows only `propext`,
`Classical.choice`, `Quot.sound`.
-/

set_option autoImplicit false
noncomputable section

namespace YangMills

open Function Filter Set MeasureTheory TopologicalSpace
open scoped Topology

namespace Hierarchy

variable {g : GaugeGroup} {C : WilsonFamily g} (T : Hierarchy C)

/-- **The amended `Properties`** (proposal §3): the working group's
`Properties` with exactly one added field, `slotLinear`, requiring Ohta's
`Hierarchy.SlotLinear`. The original four fields are carried unchanged in
`toProperties`. -/
structure AmendedProperties (order : ℕ → ℕ) : Prop where
  toProperties : T.Properties order
  slotLinear : T.SlotLinear

/-- **Target (i) — the finite-mass implication.** Every hierarchy satisfying
the amended `Properties` has finite mass, in the Jaffe–Witten sense formalised
by Ohta as `WightmanTheory.HasFiniteMass`:
`theory.energyMomentum.projection {p | 0 < time p} ≠ 0`.
This is Ohta's `Hierarchy.Properties.hasFiniteMass` applied to the two fields
of the amended structure. -/
theorem AmendedProperties.hasFiniteMass {order : ℕ → ℕ}
    (h : T.AmendedProperties order) : T.theory.HasFiniteMass :=
  h.toProperties.hasFiniteMass h.slotLinear

/-- **The secondary amendment's hypothesis** (proposal §5): the boundary
integrands of `T` — the exact integrand of the `Reconstructed.boundary`
clause — are `Integrable` (against the volume measure on `Points n`, the
measure of the clause's Bochner integral) for all sufficiently small
`r > 0`. -/
def BoundaryIntegrable : Prop :=
  ∀ {n : ℕ} (v : Fin n → T.Tag) (height : Fin n → ℝ) (tests : Fin n → TestFunction),
    ∀ᶠ r : ℝ in 𝓝[>] 0, Integrable (fun x : Points n =>
      T.continuation v (complexShift r height x) (spatialPoints x) * tensorTest tests x)
      MeasureTheory.volume

/-- **The amended `boundary` clause**: the original clause (transcribed
verbatim from `Reconstructed.boundary` in `ChallengeSpec.lean` at the pinned
commit) conjoined with `BoundaryIntegrable`. No other clause of
`Reconstructed` is amended; in particular `mixture` is untouched (see
`Reconstructed.mixture_integrable` below). -/
def BoundaryClauseAmended : Prop :=
  (∀ {n : ℕ} (v : Fin n → T.Tag) (height : Fin n → ℝ) (h : StrictMono height)
      (tests : Fin n → TestFunction),
    Tendsto (fun r => ∫ x : Points n, T.continuation v (complexShift r height x)
        (spatialPoints x) * tensorTest tests x) (𝓝[>] 0)
      (𝓝 (T.theory.fields.vacuumExpectation (fun i => T.toLabel (v i).1 (v i).2) tests))) ∧
  T.BoundaryIntegrable

/-- The amended boundary clause is exactly the original clause plus the
integrability hypothesis. (Assembly only; no new content.) -/
theorem Reconstructed.boundary_amended (hR : T.Reconstructed)
    (hI : T.BoundaryIntegrable) : T.BoundaryClauseAmended :=
  ⟨hR.boundary, hI⟩

/-- **Target (iii), second half — `mixture` needs no integrability
hypothesis.** The integrand of the `mixture` clause is already integrable:
`characterContinuity` makes it continuous, `Character` is compact, and
`normalized` makes `phaseMeasure` a probability measure.

PROOF WITHHELD AT MILESTONE 1 (`sorry`): the statement is the deliverable
here; the proof (continuity + compactness + finite measure) is milestone 2. -/
theorem Reconstructed.mixture_integrable (hR : T.Reconstructed) {n : ℕ}
    (a : Fin n → T.Tag) (x : Points n) (h : x ∈ WilsonFamily.separated n) :
    Integrable (fun i => T.correlation (some i) a x) T.phaseMeasure := by
  haveI : IsProbabilityMeasure T.phaseMeasure := hR.normalized
    exact (hR.characterContinuity a x h).integrable_of_hasCompactSupport
        (isCompact_univ.of_isClosed_subset isClosed_tsupport (subset_univ _))

end Hierarchy

/-- **`JointExistence` for the amended specification**: the working group's
`JointExistence` with `Properties` replaced by `Hierarchy.AmendedProperties`.
-/
def AmendedJointExistence : Prop :=
  ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g, WilsonRegularity C ∧
    ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
      ∃ T : Hierarchy C, T.AmendedProperties (p ∘ q)

/-- **Target (ii) — satisfiability of the amended specification.** The
accepted construction's hierarchy satisfies the amended `Properties`, so the
amended `JointExistence` is inhabited by the existing submission: the
amendment excludes no intended model. Mechanical repackaging of Ohta's
`jointExistence_slotLinear_finiteMass`, which produces, for the same
hierarchy, `Properties`, `SlotLinear`, and `HasFiniteMass` together.
Complete proof, NOT YET COMPILED — status CLAIMED/unverified. -/
theorem amendedJointExistence : AmendedJointExistence := by
  intro g hg
  obtain ⟨C, hreg, hC⟩ := jointExistence_slotLinear_finiteMass g hg
  refine ⟨C, hreg, fun p hp => ?_⟩
  obtain ⟨q, hq, T, hP, hL, _hM⟩ := hC p hp
  exact ⟨q, hq, T, ⟨hP, hL⟩⟩

/-- **Target (iii), first half — the strengthened boundary clause is still
satisfied by the accepted construction.** Same quantifier shape as
`amendedJointExistence`, with the additional conclusion that the constructed
hierarchy's boundary integrands are integrable for all sufficiently small
`r > 0` (together with `Properties.reconstruction.boundary`, which the
hierarchy already has, this gives `BoundaryClauseAmended` via
`Hierarchy.Reconstructed.boundary_amended`).

PROOF WITHHELD AT MILESTONE 1 (`sorry`): unlike (i) and (ii), this is not in
Ohta. It requires real work on the construction's `continuation` (built from
`classMoment` evaluated against Schwartz test functions); whether it holds as
stated, or needs a temperedness side-condition, is the paper's main open
technical question and is scoped at milestone 2. -/
theorem jointExistence_amended_boundary :
    ∀ g : GaugeGroup, g.IsSimple → ∃ C : WilsonFamily g, WilsonRegularity C ∧
      ∀ p : ℕ → ℕ, StrictMono p → ∃ q : ℕ → ℕ, StrictMono q ∧
        ∃ T : Hierarchy C, T.AmendedProperties (p ∘ q) ∧ T.BoundaryIntegrable := by
  sorry

end YangMills
