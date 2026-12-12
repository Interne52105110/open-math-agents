import OMAStatements.S_mo_467528
import Mathlib

/-!
Each stabilizer depends only on the support. Count the images of the nonempty supports.
-/

open OMA.S_mo_467528 in
theorem OMA.solution : type_of% @OMA.S_mo_467528.main := by
  classical
  intro G K _ m χ
  have eq : ∀ z w : Fin (m+1) → K, (∀ i, z i ≠ 0 ↔ w i ≠ 0) →
      projStab χ z = projStab χ w := by
    intro z w h
    ext g
    simp only [projStab, Set.mem_ofPred_eq, mul_eq_mul_right_iff]
    simp_rw [show ∀ i, z i = 0 ↔ w i = 0 from fun i => not_iff_not.mp (h i)]
  refine ⟨eq, ?_⟩
  intro S hS
  let U : Finset (Finset (Fin (m+1))) := Finset.univ.erase ∅
  let F := fun t : Finset (Fin (m+1)) => projStab χ (fun i => if i ∈ t then 1 else 0)
  have sub : S ⊆ U.image F := by
    intro H hH
    obtain ⟨z,hz,rfl⟩ := hS H hH
    let t := Finset.univ.filter (fun i => z i ≠ 0)
    have ht : t ≠ ∅ := by
      intro e
      apply hz
      funext i
      by_contra hi
      have hi' : i ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      simp [e] at hi'
    exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨ht, Finset.mem_univ _⟩,
      eq _ _ (by intro i; simp [t])⟩
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  simp [U, Finset.card_erase_of_mem] at h
  have hp : 0 < (2 : ℕ) ^ (m+1) := by positivity
  exact ⟨h, by omega⟩
