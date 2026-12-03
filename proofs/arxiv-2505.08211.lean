import OMAStatements.S_arxiv_2505_08211
import Mathlib

/-!
The columns of [i] are the first i columns (the order embedding is c ↦ c). Column c of the braid
matrix B_j is the identity column unless c + 1 ∈ {j, j + 1}. If i < j no special column occurs,
so the two submatrices agree. If j < i both special columns a, b lie in [i], and the new
submatrix has columns z A_a + A_b and -A_a in place of A_a and A_b; it is obtained from A by three
column additions (b += (z - 1) a, a += b, b -= a), each preserving the determinant.
-/

open OMA.S_arxiv_2505_08211 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2505_08211.main := by
  intro k i j _hi1 _hik _hj1 _hjk hij M z I _hI h
  have hB : ∀ r c : Fin k, braidMatrix k j z r c =
      if r.val + 1 = j ∧ c.val + 1 = j then z
      else if r.val + 1 = j ∧ c.val + 1 = j + 1 then -1
      else if r.val + 1 = j + 1 ∧ c.val + 1 = j then 1
      else if r.val + 1 = j + 1 ∧ c.val + 1 = j + 1 then 0
      else (1 : Matrix (Fin k) (Fin k) ℂ) r c := fun _ _ => rfl
  have colEq : ∀ c : Fin k, c.val + 1 ≠ j → c.val + 1 ≠ j + 1 → ∀ r,
      (M * braidMatrix k j z) r c = M r c := by
    intro c h1 h2 r
    have hBc : ∀ s, braidMatrix k j z s c = (1 : Matrix (Fin k) (Fin k) ℂ) s c := by
      intro s
      have n1 : ¬(s.val + 1 = j ∧ c.val + 1 = j) := fun hh => h1 hh.2
      have n2 : ¬(s.val + 1 = j ∧ c.val + 1 = j + 1) := fun hh => h2 hh.2
      have n3 : ¬(s.val + 1 = j + 1 ∧ c.val + 1 = j) := fun hh => h1 hh.2
      have n4 : ¬(s.val + 1 = j + 1 ∧ c.val + 1 = j + 1) := fun hh => h2 hh.2
      rw [hB, if_neg n1, if_neg n2, if_neg n3, if_neg n4]
    have e : (M * braidMatrix k j z) r c = (M * (1 : Matrix (Fin k) (Fin k) ℂ)) r c := by
      simp only [Matrix.mul_apply, hBc]
    rw [e, Matrix.mul_one]
  have hBx : ∀ x c : Fin k, x.val + 1 ≠ j → x.val ≠ j → x ≠ c → braidMatrix k j z x c = 0 := by
    intro x c h1 h2 h3
    have m1 : ¬(x.val + 1 = j ∧ c.val + 1 = j) := fun hh => h1 hh.1
    have m2 : ¬(x.val + 1 = j ∧ c.val + 1 = j + 1) := fun hh => h1 hh.1
    have m3 : ¬(x.val + 1 = j + 1 ∧ c.val + 1 = j) := fun hh => h2 (by have := hh.1; omega)
    have m4 : ¬(x.val + 1 = j + 1 ∧ c.val + 1 = j + 1) := fun hh => h2 (by have := hh.1; omega)
    rw [hB, if_neg m1, if_neg m2, if_neg m3, if_neg m4, Matrix.one_apply_ne h3]
  have colA : ∀ C C' : Fin k, C.val + 1 = j → C'.val = j → ∀ R,
      (M * braidMatrix k j z) R C = z * M R C + M R C' := by
    intro C C' hC hC' R
    have hne : C ≠ C' := fun e => (show C.val ≠ C'.val by omega) (congrArg Fin.val e)
    have e1 : braidMatrix k j z C C = z := by rw [hB, if_pos (And.intro hC hC)]
    have n1 : ¬(C'.val + 1 = j ∧ C.val + 1 = j) := fun hh => by have := hh.1; omega
    have n2 : ¬(C'.val + 1 = j ∧ C.val + 1 = j + 1) := fun hh => by have := hh.1; omega
    have p3 : C'.val + 1 = j + 1 ∧ C.val + 1 = j := And.intro (by omega) hC
    have e2 : braidMatrix k j z C' C = 1 := by rw [hB, if_neg n1, if_neg n2, if_pos p3]
    rw [Matrix.mul_apply, Fintype.sum_eq_add C C' hne, e1, e2]
    · ring
    · intro x hx
      rw [hBx x C (fun e => hx.1 (Fin.ext (by omega))) (fun e => hx.2 (Fin.ext (by omega))) hx.1,
        mul_zero]
  have colB : ∀ C C' : Fin k, C.val + 1 = j → C'.val = j → ∀ R,
      (M * braidMatrix k j z) R C' = -M R C := by
    intro C C' hC hC' R
    have hne : C ≠ C' := fun e => (show C.val ≠ C'.val by omega) (congrArg Fin.val e)
    have q1 : ¬(C.val + 1 = j ∧ C'.val + 1 = j) := fun hh => by have := hh.2; omega
    have q2 : C.val + 1 = j ∧ C'.val + 1 = j + 1 := And.intro hC (by omega)
    have e1 : braidMatrix k j z C C' = -1 := by rw [hB, if_neg q1, if_pos q2]
    have r1 : ¬(C'.val + 1 = j ∧ C'.val + 1 = j) := fun hh => by have := hh.1; omega
    have r2 : ¬(C'.val + 1 = j ∧ C'.val + 1 = j + 1) := fun hh => by have := hh.1; omega
    have r3 : ¬(C'.val + 1 = j + 1 ∧ C'.val + 1 = j) := fun hh => by have := hh.2; omega
    have r4 : C'.val + 1 = j + 1 ∧ C'.val + 1 = j + 1 := And.intro (by omega) (by omega)
    have e2 : braidMatrix k j z C' C' = 0 := by
      rw [hB, if_neg r1, if_neg r2, if_neg r3, if_pos r4]
    rw [Matrix.mul_apply, Fintype.sum_eq_add C C' hne, e1, e2]
    · ring
    · intro x hx
      rw [hBx x C' (fun e => hx.1 (Fin.ext (by omega))) (fun e => hx.2 (Fin.ext (by omega))) hx.2,
        mul_zero]
  have hdet : ∀ (A A' : Matrix (Fin I.card) (Fin I.card) ℂ) (a b : Fin I.card), a ≠ b →
      (∀ r, A' r a = z * A r a + A r b) → (∀ r, A' r b = -A r a) →
      (∀ r c, c ≠ a → c ≠ b → A' r c = A r c) → A'.det = A.det := by
    intro A A' a b hab ha hb hc
    have step : ∀ (X : Matrix (Fin I.card) (Fin I.card) ℂ) (p q : Fin I.card), p ≠ q → ∀ w : ℂ,
        ∃ Y : Matrix (Fin I.card) (Fin I.card) ℂ, Y.det = X.det ∧
          (∀ r, Y r p = X r p + w * X r q) ∧ ∀ r c, c ≠ p → Y r c = X r c := by
      intro X p q hpq w
      refine ⟨Matrix.updateCol X p fun r => X r p + w • X r q,
        Matrix.det_updateCol_add_smul_self X hpq w, fun r => ?_, fun r c hcp => ?_⟩
      · simp only [Matrix.updateCol_self, smul_eq_mul]
      · exact Matrix.updateCol_ne hcp
    obtain ⟨A1, d1, h1b, h1o⟩ := step A b a hab.symm (z - 1)
    obtain ⟨A2, d2, h2a, h2o⟩ := step A1 a b hab 1
    obtain ⟨A3, d3, h3b, h3o⟩ := step A2 b a hab.symm (-1)
    have hA : A' = A3 := by
      ext r c
      by_cases hca : c = a
      · rw [hca, h3o r a hab, h2a, h1o r a hab, h1b, ha]
        ring
      · by_cases hcb : c = b
        · rw [hcb, h3b, h2o r b hab.symm, h2a, h1o r a hab, h1b, hb]
          ring
        · rw [h3o r c hcb, h2o r c hca, h1o r c hcb, hc r c hca hcb]
    rw [hA, d3, d2, d1]
  have hcol : ∀ a : Fin I.card, ((firstIndices k i).orderEmbOfFin h a).val = a.val := by
    have key := Finset.orderEmbOfFin_unique h
      (f := fun x : Fin I.card => (⟨x.val, by have := x.isLt; omega⟩ : Fin k))
      (fun x => by
        rw [firstIndices, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, show x.val < i by have := x.isLt; omega⟩)
      (fun _ _ hxy => hxy)
    intro a
    exact (congrArg Fin.val (congrFun key a)).symm
  have hcolv : ∀ (m : ℕ) (hm : m < I.card),
      ((firstIndices k i).orderEmbOfFin h ⟨m, hm⟩).val = m := fun m hm => hcol ⟨m, hm⟩
  unfold minor
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · congr 1
    ext r c
    simp only [Matrix.submatrix_apply]
    have h3 := hcol c
    have h4 := c.isLt
    refine colEq _ ?_ ?_ _ <;> omega
  · have hjn : j < I.card := by omega
    refine hdet _ _ ⟨j - 1, by omega⟩ ⟨j, hjn⟩
      (fun e => (show j - 1 ≠ j by omega) (congrArg Fin.val e)) ?_ ?_ ?_
    · intro r
      simp only [Matrix.submatrix_apply]
      exact colA _ _ (by rw [hcolv]; omega) (hcolv _ _) _
    · intro r
      simp only [Matrix.submatrix_apply]
      exact colB _ _ (by rw [hcolv]; omega) (hcolv _ _) _
    · intro r c hca hcb
      simp only [Matrix.submatrix_apply]
      have h1 : c.val ≠ j - 1 := fun e => hca (Fin.ext e)
      have h2 : c.val ≠ j := fun e => hcb (Fin.ext e)
      have h3 := hcol c
      refine colEq _ ?_ ?_ _ <;> omega
