import OMAStatements.S_mo_287146
import Mathlib

/-!
Parts 1 and 2 are linear arithmetic once the pairing is expanded with left linearity and
symmetry. Part 3: the custom finite sums and products are identified with `Finset` sums,
`prodExcept a i * a i = finProd a`, and the energy identity is checked termwise, the two
squared terms vanishing because each row sum `∑ j, w i j * a j` is zero.
-/

open OMA.S_mo_287146 in
theorem OMA.solution : type_of% @OMA.S_mo_287146.main := by
  have hsq : ∀ l : List ℕ, 0 ≤ sumSq l ∧ (sumSq l = 0 → ∀ m ∈ l, m = 0) := by
    intro l
    induction l with
    | nil => exact ⟨le_refl 0, fun _ m hm => by simp at hm⟩
    | cons x xs ih =>
      have h0 : sumSq (x :: xs) = (x : ℤ) * (x : ℤ) + sumSq xs := rfl
      have hx0 := mul_self_nonneg (x : ℤ)
      rw [h0]
      refine ⟨by linarith [ih.1], fun h m hm => ?_⟩
      have hx : (x : ℤ) * (x : ℤ) = 0 := by linarith [ih.1]
      rcases List.mem_cons.mp hm with rfl | hm'
      · have := mul_self_eq_zero.mp hx
        exact_mod_cast this
      · exact ih.2 (by linarith [ih.1]) m hm'
  have hS : ∀ n (f : Fin n → ℤ), finSum f = ∑ i, f i := by
    intro n
    induction n with
    | zero => intro f; rw [Finset.univ_eq_empty, Finset.sum_empty]; rfl
    | succ m ih => intro f; rw [Fin.sum_univ_castSucc, ← ih]; rfl
  have hPpos : ∀ n (a : Fin n → ℕ), (∀ i, 0 < a i) → 0 < finProd a := by
    intro n
    induction n with
    | zero => intro a _; exact one_pos
    | succ m ih =>
      intro a ha
      show 0 < finProd (fun j : Fin m => a j.castSucc) * (a (Fin.last m) : ℤ)
      exact mul_pos (ih _ (fun j => ha _)) (by exact_mod_cast ha _)
  have hPE : ∀ n (a : Fin n → ℕ) (i : Fin n), prodExcept a i * (a i : ℤ) = finProd a := by
    intro n
    induction n with
    | zero => intro a i; exact i.elim0
    | succ m ih =>
      intro a i
      by_cases hi : i.val < m
      · have h1 := ih (fun j : Fin m => a j.castSucc) ⟨i.val, hi⟩
        have h2 : (⟨i.val, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
        simp only [h2] at h1
        rw [prodExcept, dif_pos hi]
        show _ = finProd (fun j : Fin m => a j.castSucc) * (a (Fin.last m) : ℤ)
        rw [← h1]
        ring
      · have h2 : i = Fin.last m := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
        subst h2
        rw [prodExcept, dif_neg hi]
        rfl
  refine ⟨?_, ?_, ?_⟩
  · intro S C
    have hΔ : ∀ x, S.intPair (deltaDiv S C) x =
        2 * (S.intPair C.K x + (S.intPair C.D x + S.intPair C.D' x)) := by
      intro x
      rw [deltaDiv, S.int_smul_left, S.int_add_left, S.int_add_left]
    refine ⟨fun c => ?_, ?_, ?_, ?_⟩
    · rw [hΔ]
      have := C.K_nef c
      have := C.D_nef c
      have := C.D'_nef c
      linarith
    · have e1 := hΔ (deltaDiv S C)
      have eK := hΔ C.K
      have eD := hΔ C.D
      have eD' := hΔ C.D'
      have s1 := S.int_symm C.K (deltaDiv S C)
      have s2 := S.int_symm C.D (deltaDiv S C)
      have s3 := S.int_symm C.D' (deltaDiv S C)
      have t1 := S.int_symm C.D C.K
      have t2 := S.int_symm C.D' C.K
      have t3 := S.int_symm C.D' C.D
      linarith [C.K_sq, C.D_sq, C.D'_sq, C.K_D, C.K_D', C.D_D']
    · rw [hΔ]
      linarith [C.K_D, C.D_sq, C.D_D', S.int_symm C.D' C.D]
    · rw [hΔ]
      linarith [C.K_D', C.D_D', C.D'_sq]
  · intro S Dmf
    have hs := hsq Dmf.mults
    have a1 := Dmf.delta_eq Dmf.Delta
    have a2 := Dmf.delta_eq Dmf.M
    have a3 := Dmf.delta_eq Dmf.Phi
    have s1 := S.int_symm Dmf.M Dmf.Delta
    have s2 := S.int_symm Dmf.Phi Dmf.Delta
    have s3 := S.int_symm Dmf.Phi Dmf.M
    have b1 := Dmf.delta_nef_Phi
    have b2 := Dmf.M_nef_Phi
    have b3 := Dmf.delta_sq_zero
    have b4 := Dmf.mtilde_sq_zero
    have b5 := Dmf.blowup_formula
    have hMM : S.intPair Dmf.M Dmf.M = 0 := by linarith [hs.1]
    have hs0 : sumSq Dmf.mults = 0 := by linarith
    refine ⟨hMM, by linarith, by linarith, by linarith, hs.2 hs0, fun D h1 h2 h3 => ?_⟩
    have := Dmf.delta_eq D
    have := S.int_symm D Dmf.Delta
    have := S.int_symm D Dmf.M
    have := S.int_symm D Dmf.Phi
    linarith
  · intro n w a z hw hw0 ha hrow
    simp only [fibSelf, fibEnergy, hS] at hrow ⊢
    have hp : ∀ i, prodExcept a i * (a i : ℤ) = finProd a := hPE n a
    have hP := hPpos n a ha
    have key : ∀ i j, w i j * (a i : ℤ) * (a j : ℤ) *
        (prodExcept a i * z i - prodExcept a j * z j) *
        (prodExcept a i * z i - prodExcept a j * z j) =
        w i j * (a j : ℤ) * ((a i : ℤ) * prodExcept a i ^ 2 * z i ^ 2) +
        w j i * (a i : ℤ) * ((a j : ℤ) * prodExcept a j ^ 2 * z j ^ 2) -
        2 * finProd a * finProd a * (w i j * z i * z j) := by
      intro i j
      linear_combination ((a i : ℤ) * (a j : ℤ) * prodExcept a j ^ 2 * z j ^ 2) * hw i j +
        (-2 * w i j * z i * z j * prodExcept a j * (a j : ℤ)) * hp i +
        (-2 * w i j * z i * z j * finProd a) * hp j
    have h1 : ∑ i, ∑ j, w i j * (a j : ℤ) * ((a i : ℤ) * prodExcept a i ^ 2 * z i ^ 2) = 0 :=
      Finset.sum_eq_zero (fun i _ => by rw [← Finset.sum_mul, hrow i, zero_mul])
    have h2 : ∑ i, ∑ j, w j i * (a i : ℤ) * ((a j : ℤ) * prodExcept a j ^ 2 * z j ^ 2) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero (fun j _ => by rw [← Finset.sum_mul, hrow j, zero_mul])
    have hE : ∑ i, ∑ j, w i j * (a i : ℤ) * (a j : ℤ) *
        (prodExcept a i * z i - prodExcept a j * z j) *
        (prodExcept a i * z i - prodExcept a j * z j) =
        -(2 * finProd a * finProd a * ∑ i, ∑ j, w i j * z i * z j) := by
      calc _ = ∑ i, ∑ j, (w i j * (a j : ℤ) * ((a i : ℤ) * prodExcept a i ^ 2 * z i ^ 2) +
            w j i * (a i : ℤ) * ((a j : ℤ) * prodExcept a j ^ 2 * z j ^ 2) -
            2 * finProd a * finProd a * (w i j * z i * z j)) :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => key i j))
        _ = (∑ i, ∑ j, w i j * (a j : ℤ) * ((a i : ℤ) * prodExcept a i ^ 2 * z i ^ 2)) +
            (∑ i, ∑ j, w j i * (a i : ℤ) * ((a j : ℤ) * prodExcept a j ^ 2 * z j ^ 2)) -
            2 * finProd a * finProd a * ∑ i, ∑ j, w i j * z i * z j := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        _ = _ := by rw [h1, h2]; ring
    have hterm : ∀ i j, 0 ≤ w i j * (a i : ℤ) * (a j : ℤ) *
        (prodExcept a i * z i - prodExcept a j * z j) *
        (prodExcept a i * z i - prodExcept a j * z j) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [sub_self, mul_zero, le_refl]
      · have h := mul_nonneg (mul_nonneg (mul_nonneg (hw0 i j hij)
          (Nat.cast_nonneg (α := ℤ) (a i))) (Nat.cast_nonneg (α := ℤ) (a j)))
          (mul_self_nonneg (prodExcept a i * z i - prodExcept a j * z j))
        exact h.trans_eq (by ring)
    have hEn := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hterm i j))
    refine ⟨by rw [hE]; ring, ?_, ?_⟩
    · by_contra h
      rw [not_le] at h
      have := mul_pos (mul_pos (mul_pos (two_pos : (0 : ℤ) < 2) hP) hP) h
      rw [hE] at hEn
      linarith
    · intro hZ i j hij hwpos
      have hE0 : ∑ i, ∑ j, w i j * (a i : ℤ) * (a j : ℤ) *
          (prodExcept a i * z i - prodExcept a j * z j) *
          (prodExcept a i * z i - prodExcept a j * z j) = 0 := by
        rw [hE, hZ]; ring
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => hterm i j))).mp hE0 i
        (Finset.mem_univ _)
      have hij0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm i j)).mp hi j
        (Finset.mem_univ _)
      have hX : 0 < w i j * (a i : ℤ) * (a j : ℤ) :=
        mul_pos (mul_pos hwpos (by exact_mod_cast ha i)) (by exact_mod_cast ha j)
      have hd : (prodExcept a i * z i - prodExcept a j * z j) *
          (prodExcept a i * z i - prodExcept a j * z j) = 0 := by
        have h3 : w i j * (a i : ℤ) * (a j : ℤ) * ((prodExcept a i * z i - prodExcept a j * z j) *
            (prodExcept a i * z i - prodExcept a j * z j)) = 0 := by
          rw [← hij0]; ring
        rcases mul_eq_zero.mp h3 with h | h
        · exact absurd h hX.ne'
        · exact h
      have hd' := mul_self_eq_zero.mp hd
      apply mul_left_cancel₀ hP.ne'
      linear_combination (-(a j : ℤ) * z i) * hp i + ((a i : ℤ) * z j) * hp j +
        ((a i : ℤ) * (a j : ℤ)) * hd'
