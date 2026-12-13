import OMAStatements.S_mo_444332
import Mathlib

/-!
Propagate the vanishing entries by induction. Every differential then has
zero source or target. For the example use functions on a subtype of Unit.
-/

open OMA.S_mo_444332 in
theorem OMA.solution : type_of% @OMA.S_mo_444332.main := by
  constructor
  · intro k _ E _ _ d sub iso
    have lift (r : ℕ) (hr : 2 ≤ r) (p q : ℤ) (h : Subsingleton (E 2 p q)) :
        Subsingleton (E r p q) := by
      induction r, hr using Nat.le_induction with
      | base => exact h
      | succ r _ ih => exact sub r p q ih
    have zero (r : ℕ) (hr : 2 ≤ r) (p q : ℤ)
        (h : Subsingleton (E 2 p q) ∨ Subsingleton (E 2 (p + r) (q - r + 1))) :
        d r p q = 0 := by
      apply LinearMap.ext
      intro x
      rcases h with h | h
      · rw [(lift r hr _ _ h).elim x 0, map_zero, LinearMap.zero_apply]
      · exact (lift r hr _ _ h).elim _ _
    have stable (hd : ∀ r : ℕ, 2 ≤ r → ∀ p q, d r p q = 0)
        (r : ℕ) (hr : 2 ≤ r) (p q : ℤ) : Nonempty (E r p q ≃ₗ[k] E 2 p q) := by
      induction r, hr using Nat.le_induction with
      | base => exact ⟨LinearEquiv.refl _ _⟩
      | succ r hr ih =>
        obtain ⟨e⟩ := iso r p q (hd r hr _ _) (fun x => by
          rw [hd r hr, LinearMap.zero_apply])
        exact ⟨e.trans ih.some⟩
    constructor
    · rintro ⟨a, h⟩
      have hd : ∀ r : ℕ, 2 ≤ r → ∀ p q, d r p q = 0 := by
        intro r hr p q
        apply zero r hr
        by_cases he : q = a
        · exact Or.inr (h _ _ (by omega))
        · exact Or.inl (h _ _ he)
      exact ⟨hd, stable hd⟩
    · rintro ⟨a, h⟩
      have hd : ∀ r : ℕ, 2 ≤ r → ∀ p q, d r p q = 0 := by
        intro r hr p q
        apply zero r hr
        by_cases he : p = a ∨ p = a + 1
        · exact Or.inr (h _ _ (by omega) (by omega))
        · exact Or.inl (h _ _ (by omega) (by omega))
      exact ⟨hd, stable hd⟩
  · intro k _
    let I := fun p q : ℤ => {_u : Unit // 0 ≤ p ∧ p ≤ 2 ∧ 0 ≤ q ∧ q ≤ 1}
    let E := fun (_ : ℕ) (p q : ℤ) => I p q → k
    let d : ∀ (r : ℕ) (p q : ℤ), E r p q →ₗ[k] E r (p + r) (q - r + 1) :=
      fun r p q => if h : 0 ≤ p ∧ p ≤ 2 ∧ 0 ≤ q ∧ q ≤ 1 then
        { toFun := fun x _ => x ⟨(), h⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        else 0
    refine ⟨E, inferInstance, inferInstance, d, ?_, ?_⟩
    · intro r p q h
      constructor
      intro x y
      funext i
      have hi := i.property
      omega
    · intro h
      have he := DFunLike.congr_fun h (fun _ => (1 : k))
      have hc := congrFun he (⟨(), by norm_num⟩ : I (0 + (2 : ℕ)) (1 - (2 : ℕ) + 1))
      exact one_ne_zero (show (1 : k) = 0 from hc)
