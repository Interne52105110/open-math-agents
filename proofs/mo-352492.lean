import OMAStatements.S_mo_352492
import Mathlib

/-!
The difference of the embeddings detects the second integer coordinate.
Use upper triangular matrices with powers of a contracting unit.
The volume bound follows from a coarse upper bound on pi.
-/

open OMA.S_mo_352492 in
theorem OMA.solution : type_of% @OMA.S_mo_352492.main := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlo : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hhi : Real.sqrt 5 < 3 := by nlinarith
  have small (x : O5) (h : |emb1 x| < 1) (k : |emb2 x| < 1) : x = 0 := by
    obtain ⟨a,b⟩ := x
    simp only [emb1, emb2, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, abs_lt] at h k
    have hb : b = 0 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with hn|hn
      · have : (b : ℝ) ≤ -1 := by exact_mod_cast (show b ≤ -1 by omega)
        nlinarith
      · have : (1 : ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
        nlinarith
    subst b
    have hl : (-1 : ℝ) < (a : ℝ) := by simpa using h.1
    have hu : (a : ℝ) < 1 := by simpa using h.2
    have hl' : (-1 : ℤ) < a := by exact_mod_cast hl
    have hu' : a < 1 := by exact_mod_cast hu
    have ha : a = 0 := by omega
    subst a
    rfl
  have close (A B : Matrix.SpecialLinearGroup (Fin 2) O5)
      (h : ∀ i j, |emb1 (A.1 i j) - emb1 (B.1 i j)| < 1)
      (k : ∀ i j, |emb2 (A.1 i j) - emb2 (B.1 i j)| < 1) : A = B := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    exact sub_eq_zero.mp (small (A.1 i j - B.1 i j)
      (by rw [map_sub]; exact h i j) (by rw [map_sub]; exact k i j))
  let T (x : O5) : Matrix.SpecialLinearGroup (Fin 2) O5 :=
    ⟨!![1,x;0,1], by simp [Matrix.det_fin_two]⟩
  have ne (x : O5) (hx : emb1 x ≠ 0) : T x ≠ 1 := by
    intro he
    have he' : x = (1 : Matrix (Fin 2) (Fin 2) O5) 0 1 :=
      congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) O5 => A.1 0 1) he
    simp at he'
    exact hx (by rw [he', map_zero])
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A B e
    apply close A B
    · intro i j
      change |(hilbertModularEmb A).1.1 i j - (hilbertModularEmb B).1.1 i j| < 1
      simp [e]
    · intro i j
      change |(hilbertModularEmb A).2.1 i j - (hilbertModularEmb B).2.1 i j| < 1
      simp [e]
  · intro A h k
    apply close A 1
    · intro i j
      change |(hilbertModularEmb A).1.1 i j - (hilbertModularEmb 1).1.1 i j| < 1
      rw [map_one]
      exact h i j
    · intro i j
      change |(hilbertModularEmb A).2.1 i j - (hilbertModularEmb 1).2.1 i j| < 1
      rw [map_one]
      exact k i j
  · intro ε hε
    let x : O5 := ⟨-1,1⟩
    have hx : 0 < emb1 x ∧ emb1 x < 1 := by
      change 0 < ((-1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * ((1 + Real.sqrt 5) / 2) ∧
        ((-1 : ℤ) : ℝ) + ((1 : ℤ) : ℝ) * ((1 + Real.sqrt 5) / 2) < 1
      push_cast
      constructor <;> linarith
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hx.2
    have hp : 0 < emb1 (x ^ n) := by rw [map_pow]; exact pow_pos hx.1 _
    refine ⟨T (x ^ n), ne _ hp.ne', ?_⟩
    intro i j
    change |emb1 ((T (x ^ n)).1 i j) - _| < ε
    fin_cases i <;> fin_cases j <;> simp [T, hε, abs_of_pos hx.1, hn]
  · have sq (f : O5 →+* ℝ) : ((Matrix.SpecialLinearGroup.map f (T 1)).1 - 1) ^ 2 = 0 := by
      change (((T 1).1.map f - (1 : Matrix (Fin 2) (Fin 2) ℝ)) ^ 2) = 0
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pow_two, Matrix.mul_apply, Fin.sum_univ_two, T]
    exact ⟨T 1, ne _ (by simp), sq emb1, sq emb2⟩
  · unfold prasadEPVol
    field_simp
    norm_num
  · unfold prasadEPVol
    field_simp
    norm_num
  · intro D z r hd hz hr
    have hD : 2 ≤ Real.sqrt D := by nlinarith [Real.sq_sqrt (show 0 ≤ D by linarith), Real.sqrt_nonneg D]
    have hπ : (2 * Real.pi ^ 2) ^ 2 ≤ (2 * (3.2 : ℝ) ^ 2) ^ 2 := by
      have : Real.pi ≤ 3.2 := by linarith [Real.pi_lt_d2]
      gcongr
    unfold prasadEPVol
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    calc
      _ < 2 * (8 * 2) * 1 * (1 : ℝ) := by linarith
      _ ≤ _ := by gcongr
