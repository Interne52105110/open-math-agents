import OMAStatements.S_mo_376899
import Mathlib

/-!
Coassociativity handles the first coface, and naturality commutes it past
the others. The signed array cancels by peeling off its first row and column.
-/

open OMA.S_mo_376899 CategoryTheory CategoryTheory.Preadditive in
theorem OMA.solution : type_of% @OMA.S_mo_376899.main := by
  constructor
  · intro C D _ _ L R adj
    rfl
  intro D _ _ G n X
  have faces (m : ℕ) (i j : Fin (m+1)) (h : i ≤ j) :
      coface G m i X ≫ coface G (m+1) j.succ X =
      coface G m j X ≫ coface G (m+1) i.castSucc X := by
    induction m with
    | zero =>
      have hi : i = 0 := by apply Fin.ext; change _ = 0; omega
      have hj : j = 0 := by apply Fin.ext; change _ = 0; omega
      subst i j
      exact G.coassoc X
    | succ m ih =>
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero => exact G.coassoc (iterObj G m X)
        | succ j => exact (G.δ.naturality (coface G m j X)).symm
      | succ i =>
        cases j using Fin.cases with
        | zero => exact False.elim (Nat.not_succ_le_zero i.val h)
        | succ j =>
          change G.map (coface G m i X) ≫ G.map (coface G (m+1) j.succ X) =
            G.map (coface G m j X) ≫ G.map (coface G (m+1) i.castSucc X)
          rw [← G.map_comp, ← G.map_comp, ih i j (Nat.le_of_succ_le_succ h)]
  refine ⟨faces n, ?_⟩
  have cancel (A : Type _) [AddCommGroup A] (m : ℕ) (f : Fin m → Fin (m+1) → A)
      (h : ∀ i j : Fin m, i ≤ j → f i j.succ = -f j i.castSucc) :
      ∑ i, ∑ j, f i j = 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have he := ih (fun i j => f i.succ j.succ)
        (fun i j hij => h i.succ j.succ (Nat.succ_le_succ hij))
      have split (i : Fin (m+1)) := Fin.sum_univ_succ (f i)
      simp_rw [split]
      rw [Finset.sum_add_distrib, Fin.sum_univ_succ (fun i : Fin (m+1) =>
        ∑ j : Fin (m+1), f i j.succ), he, add_zero]
      have neg (j : Fin (m+1)) := h 0 j (Fin.zero_le _)
      simp only [neg, Fin.castSucc_zero, Finset.sum_neg_distrib, add_neg_cancel]
  unfold coboundary
  simp only [sum_comp, comp_sum, zsmul_comp, comp_zsmul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply cancel
  intro i j hij
  rw [faces n i j hij, Fin.val_succ, Fin.val_castSucc, pow_succ]
  simp [mul_comm]
