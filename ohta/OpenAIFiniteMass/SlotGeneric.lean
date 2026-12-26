import Mathlib

/-!
# Linearity in one slot of a dimension-indexed family of multilinear forms

`M e` is a multilinear form on `∏ j, Fd (e j)` for every dimension assignment `e`.  Evaluating
`M` on a list of tagged vectors `a : Fin n → Σ d, Fd d` (dimensions read off the tags) is linear
in the vector of any one slot, once its dimension is fixed.
-/

set_option autoImplicit false

namespace SlotGeneric

variable {Fd : ℕ → Type*} [∀ d, AddCommGroup (Fd d)] [∀ d, Module ℂ (Fd d)]

omit [∀ d, Module ℂ (Fd d)] in

lemma cast_add {d₁ d₂ : ℕ} (h : d₁ = d₂) (v w : Fd d₁) :
    (h ▸ (v + w) : Fd d₂) = h ▸ v + h ▸ w := by subst h; rfl

lemma cast_smul {d₁ d₂ : ℕ} (h : d₁ = d₂) (c : ℂ) (v : Fd d₁) :
    (h ▸ (c • v) : Fd d₂) = c • (h ▸ v) := by subst h; rfl

omit [∀ d, AddCommGroup (Fd d)] [∀ d, Module ℂ (Fd d)] in
lemma heq_cast {d₁ d₂ : ℕ} (h : d₁ = d₂) (v : Fd d₁) : HEq (h ▸ v : Fd d₂) v := by
  subst h; rfl

/-- Evaluation on tagged vectors. -/
def eval {n : ℕ} (M : ∀ e : Fin n → ℕ, MultilinearMap ℂ (fun j => Fd (e j)) ℂ)
    (a : Fin n → Σ d, Fd d) : ℂ :=
  M (fun j => (a j).1) (fun j => (a j).2)

theorem isLinearMap_update {n : ℕ} (M : ∀ e : Fin n → ℕ, MultilinearMap ℂ (fun j => Fd (e j)) ℂ)
    (a : Fin n → Σ d, Fd d) (i : Fin n) (d : ℕ) :
    IsLinearMap ℂ (fun v : Fd d => eval M (Function.update a i ⟨d, v⟩)) := by
  classical
  set b : Fin n → Σ d, Fd d := Function.update a i ⟨d, 0⟩ with hb
  set e : Fin n → ℕ := fun j => (b j).1 with he
  set w : ∀ j, Fd (e j) := fun j => (b j).2 with hw
  have hei : d = e i := by simp [e, b]
  have key : ∀ v : Fd d,
      eval M (Function.update a i ⟨d, v⟩) = M e (Function.update w i (hei ▸ v)) := by
    intro v
    have hdims : (fun j => (Function.update a i ⟨d, v⟩ j).1) = e := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [e, b]
      · simp [e, b, Function.update_of_ne hj]
    have hsig : (⟨fun j => (Function.update a i ⟨d, v⟩ j).1,
        fun j => (Function.update a i ⟨d, v⟩ j).2⟩ :
          Σ e : Fin n → ℕ, ∀ j, Fd (e j)) = ⟨e, Function.update w i (hei ▸ v)⟩ := by
      refine Sigma.ext hdims ?_
      refine Function.hfunext rfl fun j j' hjj => ?_
      cases hjj
      by_cases hj : j = i
      · subst hj
        show HEq (Function.update a j ⟨d, v⟩ j).2 (Function.update w j (hei ▸ v) j)
        have h1 : HEq (Function.update a j ⟨d, v⟩ j).2 v := by rw [Function.update_self]
        rw [Function.update_self (f := w)]
        exact h1.trans (heq_cast hei v).symm
      · show HEq (Function.update a i ⟨d, v⟩ j).2 (Function.update w i (hei ▸ v) j)
        rw [Function.update_of_ne hj (hei ▸ v) w]
        have hab : Function.update a i ⟨d, v⟩ j = b j := by
          simp [b, Function.update_of_ne hj]
        show HEq (Function.update a i ⟨d, v⟩ j).2 (b j).2
        rw [hab]
    exact congrArg (fun p : Σ e : Fin n → ℕ, ∀ j, Fd (e j) => M p.1 p.2) hsig
  refine ⟨fun v v' => ?_, fun c v => ?_⟩
  · rw [key, key, key, cast_add, MultilinearMap.map_update_add]
  · rw [key, key, cast_smul, MultilinearMap.map_update_smul, smul_eq_mul]

end SlotGeneric
