import OMAStatements.S_mo_238021
import Mathlib

/-!
Build a frame from two conjugate scalar diagonal blocks. Conjugation
permutes the rows of every frame by the same involution. Unitarity
therefore fixes the square of its determinant independently of the frame.
-/

open OMA.S_mo_238021 Matrix Complex in
theorem OMA.solution : type_of% @OMA.S_mo_238021.main := by
  intro n M _ E
  let a : ℂ := (1 + I) / 2
  let b : ℂ := (1 - I) / 2
  have ha : star a = b := by simp [a, b, sub_eq_add_neg]
  have hb : star b = a := by rw [← ha, star_star]
  have h1 : b * a + a * b = 1 := by
    unfold a b
    linear_combination -1 / 2 * Complex.I_sq
  have h2 : b * b + a * a = 0 := by
    unfold a b
    linear_combination 1 / 2 * Complex.I_sq
  let D := fun c : ℂ => diagonal (fun _ : Fin n => c)
  let B := fromBlocks (D a) (D b) (D b) (D a)
  have hB : IsDiagonalFrame B := by
    constructor
    · unfold B D
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      simp only [diagonal_conjTranspose, diagonal_mul_diagonal]
      have h11 : D (b * a) + D (a * b) = 1 := by
        ext i j
        by_cases e : i = j <;> simp [D, one_apply, e, h1]
      have h12 : D (b * b) + D (a * a) = 0 := by
        ext i j
        by_cases e : i = j <;> simp [D, e, h2]
      change fromBlocks (D (star a * a) + D (star b * b))
        (D (star a * b) + D (star b * a)) (D (star b * a) + D (star a * b))
        (D (star b * b) + D (star a * a)) = 1
      rw [ha, hb, h11, h12, add_comm (D (a * a)), add_comm (D (a * b)), h12, h11,
        fromBlocks_one]
    · intro i j
      cases j with
      | inl j =>
        change D b i j = star (D a i j)
        by_cases e : i = j <;> simp [D, e, ha]
      | inr j =>
        change D a i j = star (D b i j)
        by_cases e : i = j <;> simp [D, e, hb]
  have unit {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ)
      (h : Aᴴ * A = 1) : star A.det * A.det = 1 := by
    rw [← det_conjTranspose, ← det_mul, h, det_one]
  refine ⟨⟨B, hB⟩, ?_, ?_⟩
  · intro i j x hx
    let G := E.transition i j x
    change (fromBlocks G 0 0 ((starRingEnd ℂ).mapMatrix G)).det = 1
    rw [det_fromBlocks_zero₂₁, ← RingHom.map_det, mul_comm]
    exact unit G (E.unitary_transition i j x hx)
  · let σ : Equiv.Perm (DoubleIndex n) := Equiv.sumComm _ _
    have phase (A : Matrix (DoubleIndex n) (DoubleIndex n) ℂ) (h : IsDiagonalFrame A) :
        (Equiv.Perm.sign σ : ℂ) * A.det ^ 2 = 1 := by
      have e : (starRingEnd ℂ).mapMatrix A = A.submatrix σ id := by
        ext i j
        cases i with
        | inl i => exact (h.2 i j).symm
        | inr i =>
          change star (A (.inr i) j) = A (.inl i) j
          rw [h.2]
          exact star_star _
      rw [sq, ← mul_assoc, ← det_permute, ← e, ← RingHom.map_det]
      exact unit A h.1
    have hn : ‖B.det ^ 2‖ = 1 := by
      have h := congrArg norm (unit B hB.1)
      simpa [norm_mul, sq] using h
    let z : Circle := ⟨B.det ^ 2, by
      change dist (B.det ^ 2) 0 = 1
      rw [dist_zero_right, hn]⟩
    obtain ⟨r, hr⟩ := Circle.exp_surjective z
    refine ⟨ContinuousMap.const M r, ?_⟩
    intro i x _ A h
    change (Circle.exp r : ℂ) = _
    rw [hr]
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (phase B hB))
      ((phase B hB).trans (phase A h).symm)
