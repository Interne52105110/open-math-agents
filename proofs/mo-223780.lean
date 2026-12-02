import OMAStatements.S_mo_223780
import Mathlib

/-!
Any `k > 1 / ε` works. Entrywise `approxMat k i - fern i = tag i / (500 k)` with `0 ≤ tag ≤ 2`, and
the determinant of `numerator k i` is an explicit polynomial in `k` without positive root.
For a word `w`, the integer product `N w` of the `numerator k i` has top row `(1, 0)` modulo `5 k`,
and bottom row `(i, 0)` modulo `5 k` when `w` starts with `i`. If the rational products of `u` and
`v` are proportional, then `N u a b * N v a' b' = N v a b * N u a' b'`; reading this modulo `5 k`
shows that `u` and `v` are both empty or start with the same letter, which is then cancelled.
-/

open OMA.S_mo_223780 in
private lemma num_apply (k : ℕ) (i : Fin 3) (a b : Fin 2) :
    numerator k i a b = 5 * (k : ℤ) * C i a b + tag i a b := rfl

open OMA.S_mo_223780 in
private lemma tag_apply (i : Fin 3) :
    tag i 0 0 = 1 ∧ tag i 0 1 = 0 ∧ tag i 1 0 = (i.val : ℤ) ∧ tag i 1 1 = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

open OMA.S_mo_223780 in
private lemma tag_bound (i : Fin 3) : ∀ a b : Fin 2, 0 ≤ tag i a b ∧ tag i a b ≤ 2 := by
  obtain ⟨t00, t01, t10, t11⟩ := tag_apply i
  simp only [Fin.forall_fin_two, t00, t01, t10, t11]
  omega

open OMA.S_mo_223780 in
private lemma C_vals : ∀ i : Fin 3,
    (C i 0 0 = 85 ∧ C i 0 1 = 4 ∧ C i 1 0 = -4 ∧ C i 1 1 = 85 ∧ (i.val : ℤ) = 0) ∨
    (C i 0 0 = 20 ∧ C i 0 1 = -26 ∧ C i 1 0 = 23 ∧ C i 1 1 = 22 ∧ (i.val : ℤ) = 1) ∨
    (C i 0 0 = -15 ∧ C i 0 1 = 28 ∧ C i 1 0 = 26 ∧ C i 1 1 = 24 ∧ (i.val : ℤ) = 2) := by
  decide

open OMA.S_mo_223780 in
private lemma approx_close (k : ℕ) (hk : 0 < k) (ε : ℚ) (hε : 1 < (k : ℚ) * ε) (i : Fin 3)
    (a b : Fin 2) : |approxMat k i a b - fern i a b| < ε := by
  have hk' : (0 : ℚ) < k := Nat.cast_pos.2 hk
  have hD : (0 : ℚ) < 500 * (k : ℚ) := mul_pos (by norm_num) hk'
  have eA : approxMat k i a b * (500 * (k : ℚ)) = ((numerator k i a b : ℤ) : ℚ) :=
    div_mul_cancel₀ _ hD.ne'
  have eF : fern i a b * 100 = ((C i a b : ℤ) : ℚ) := div_mul_cancel₀ _ (by norm_num)
  rw [num_apply] at eA
  push_cast at eA
  have e : approxMat k i a b - fern i a b = ((tag i a b : ℤ) : ℚ) / (500 * (k : ℚ)) :=
    eq_div_of_mul_eq hD.ne' (by linear_combination eA - 5 * (k : ℚ) * eF)
  obtain ⟨t0, t2⟩ := tag_bound i a b
  have t0' : (0 : ℚ) ≤ ((tag i a b : ℤ) : ℚ) := by exact_mod_cast t0
  have t2' : ((tag i a b : ℤ) : ℚ) ≤ 2 := by exact_mod_cast t2
  rw [e, abs_of_nonneg (div_nonneg t0' hD.le), div_lt_iff₀ hD]
  linarith

open OMA.S_mo_223780 in
private lemma det_num_ne (k : ℕ) (hk : 0 < k) (i : Fin 3) :
    numerator k i 0 0 * numerator k i 1 1 - numerator k i 0 1 * numerator k i 1 0 ≠ 0 := by
  have hk' : (0 : ℤ) < k := by exact_mod_cast hk
  obtain ⟨t00, t01, t10, t11⟩ := tag_apply i
  intro h0
  rw [num_apply, num_apply, num_apply, num_apply, t00, t01, t10, t11] at h0
  rcases C_vals i with ⟨h00, h01, h10, h11, hi⟩ | ⟨h00, h01, h10, h11, hi⟩ |
    ⟨h00, h01, h10, h11, hi⟩ <;>
  rw [h00, h01, h10, h11, hi] at h0 <;>
  nlinarith [mul_pos hk' hk']

open OMA.S_mo_223780 in
private lemma det_ne (k : ℕ) (hk : 0 < k) (i : Fin 3) : (approxMat k i).det ≠ 0 := by
  have hD : (500 * (k : ℚ)) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hk.ne')
  have e : ∀ c d, ((numerator k i c d : ℤ) : ℚ) = approxMat k i c d * (500 * (k : ℚ)) :=
    fun c d => (div_mul_cancel₀ _ hD).symm
  intro h0
  rw [Matrix.det_fin_two] at h0
  have h1 : ((numerator k i 0 0 * numerator k i 1 1 -
      numerator k i 0 1 * numerator k i 1 0 : ℤ) : ℚ) = 0 := by
    rw [Int.cast_sub, Int.cast_mul, Int.cast_mul]
    linear_combination ((numerator k i 1 1 : ℤ) : ℚ) * e 0 0 +
      approxMat k i 0 0 * (500 * (k : ℚ)) * e 1 1 - ((numerator k i 1 0 : ℤ) : ℚ) * e 0 1 -
      approxMat k i 0 1 * (500 * (k : ℚ)) * e 1 0 + (500 * (k : ℚ)) ^ 2 * h0
  exact det_num_ne k hk i (by exact_mod_cast h1)

open OMA.S_mo_223780 in
private lemma top_row (k : ℕ) (w : List (Fin 3)) :
    ∃ x y : ℤ, (w.map (numerator k)).prod 0 0 = 1 + 5 * (k : ℤ) * x ∧
      (w.map (numerator k)).prod 0 1 = 5 * (k : ℤ) * y := by
  induction w with
  | nil => exact ⟨0, 0, by simp, by simp⟩
  | cons i w ih =>
    obtain ⟨x, y, hx, hy⟩ := ih
    obtain ⟨t00, t01, -, -⟩ := tag_apply i
    refine ⟨C i 0 0 * (1 + 5 * (k : ℤ) * x) + x + C i 0 1 * (w.map (numerator k)).prod 1 0,
      C i 0 0 * (5 * (k : ℤ) * y) + y + C i 0 1 * (w.map (numerator k)).prod 1 1, ?_, ?_⟩
    · rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two, num_apply,
        num_apply, t00, t01, hx]
      ring
    · rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two, num_apply,
        num_apply, t00, t01, hy]
      ring

open OMA.S_mo_223780 in
private lemma bot_row (k : ℕ) (i : Fin 3) (w : List (Fin 3)) :
    ∃ z t : ℤ, ((i :: w).map (numerator k)).prod 1 0 = (i.val : ℤ) + 5 * (k : ℤ) * z ∧
      ((i :: w).map (numerator k)).prod 1 1 = 5 * (k : ℤ) * t := by
  obtain ⟨x, y, hx, hy⟩ := top_row k w
  obtain ⟨-, -, t10, t11⟩ := tag_apply i
  refine ⟨C i 1 0 * (1 + 5 * (k : ℤ) * x) + (i.val : ℤ) * x +
      C i 1 1 * (w.map (numerator k)).prod 1 0,
    C i 1 0 * (5 * (k : ℤ) * y) + (i.val : ℤ) * y + C i 1 1 * (w.map (numerator k)).prod 1 1,
    ?_, ?_⟩
  · rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two, num_apply,
      num_apply, t10, t11, hx]
    ring
  · rw [List.map_cons, List.prod_cons, Matrix.mul_apply, Fin.sum_univ_two, num_apply,
      num_apply, t10, t11, hy]
    ring

open OMA.S_mo_223780 in
private lemma num_cast (k : ℕ) (hk : 0 < k) (w : List (Fin 3)) (a b : Fin 2) :
    (((w.map (numerator k)).prod a b : ℤ) : ℚ) =
      (500 * (k : ℚ)) ^ w.length * (w.map (approxMat k)).prod a b := by
  have hD : (500 * (k : ℚ)) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hk.ne')
  induction w generalizing a b with
  | nil =>
    simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, one_mul, Matrix.one_apply]
    split_ifs
    · exact Int.cast_one
    · exact Int.cast_zero
  | cons i w ih =>
    have e : ∀ c d, ((numerator k i c d : ℤ) : ℚ) = approxMat k i c d * (500 * (k : ℚ)) :=
      fun c d => (div_mul_cancel₀ _ hD).symm
    simp only [List.map_cons, List.prod_cons, List.length_cons, Matrix.mul_apply,
      Fin.sum_univ_two, Int.cast_add, Int.cast_mul, ih]
    linear_combination
      ((500 * (k : ℚ)) ^ w.length * (w.map (approxMat k)).prod 0 b) * e a 0 +
      ((500 * (k : ℚ)) ^ w.length * (w.map (approxMat k)).prod 1 b) * e a 1

open OMA.S_mo_223780 in
private lemma cross (k : ℕ) (hk : 0 < k) (u v : List (Fin 3)) (c : ℚ)
    (h : (u.map (approxMat k)).prod = c • (v.map (approxMat k)).prod) (a b a' b' : Fin 2) :
    (u.map (numerator k)).prod a b * (v.map (numerator k)).prod a' b' =
      (v.map (numerator k)).prod a b * (u.map (numerator k)).prod a' b' := by
  have hq : (((u.map (numerator k)).prod a b * (v.map (numerator k)).prod a' b' : ℤ) : ℚ) =
      (((v.map (numerator k)).prod a b * (u.map (numerator k)).prod a' b' : ℤ) : ℚ) := by
    simp only [Int.cast_mul, num_cast k hk, h, Matrix.smul_apply, smul_eq_mul]
    ring
  exact_mod_cast hq

open OMA.S_mo_223780 in
private lemma words_eq (k : ℕ) (hk : 0 < k) (hdet : ∀ i, (approxMat k i).det ≠ 0) :
    ∀ (u v : List (Fin 3)) (c : ℚ),
      (u.map (approxMat k)).prod = c • (v.map (approxMat k)).prod → u = v := by
  intro u
  induction u with
  | nil =>
    intro v c h
    cases v with
    | nil => rfl
    | cons j v =>
      exfalso
      have h1 := cross k hk [] (j :: v) c h 0 0 1 1
      obtain ⟨x, -, hx, -⟩ := top_row k (j :: v)
      obtain ⟨-, t, -, ht⟩ := bot_row k j v
      rw [hx, ht] at h1
      simp only [List.map_nil, List.prod_nil, Matrix.one_apply_eq] at h1
      obtain ⟨T, hT⟩ : ∃ T : ℤ, 5 * T = 1 := ⟨k * t - k * x, by linear_combination h1⟩
      omega
  | cons i u ih =>
    intro v c h
    cases v with
    | nil =>
      exfalso
      have h1 := cross k hk (i :: u) [] c h 0 0 1 1
      obtain ⟨x, -, hx, -⟩ := top_row k (i :: u)
      obtain ⟨-, t, -, ht⟩ := bot_row k i u
      rw [hx, ht] at h1
      simp only [List.map_nil, List.prod_nil, Matrix.one_apply_eq] at h1
      obtain ⟨T, hT⟩ : ∃ T : ℤ, 5 * T = 1 := ⟨k * t - k * x, by linear_combination -h1⟩
      omega
    | cons j v =>
      have h1 := cross k hk (i :: u) (j :: v) c h 0 0 1 0
      obtain ⟨x, -, hx, -⟩ := top_row k (i :: u)
      obtain ⟨z, -, hz, -⟩ := bot_row k i u
      obtain ⟨x', -, hx', -⟩ := top_row k (j :: v)
      obtain ⟨z', -, hz', -⟩ := bot_row k j v
      rw [hx, hz, hx', hz'] at h1
      obtain ⟨T, hT⟩ : ∃ T : ℤ, (j.val : ℤ) - (i.val : ℤ) = 5 * T :=
        ⟨k * (z + x' * (i.val : ℤ) + 5 * k * x' * z - z' - x * (j.val : ℤ) - 5 * k * x * z'),
          by linear_combination h1⟩
      have hij : i = j := Fin.ext (by omega)
      subst hij
      have hu : IsUnit (approxMat k i) :=
        (Matrix.isUnit_iff_isUnit_det (approxMat k i)).2 (IsUnit.mk0 _ (hdet i))
      have h2 : (u.map (approxMat k)).prod = c • (v.map (approxMat k)).prod := by
        apply hu.mul_left_cancel
        rw [Matrix.mul_smul]
        simpa only [List.map_cons, List.prod_cons] using h
      rw [ih v c h2]

theorem OMA.solution : type_of% @OMA.S_mo_223780.main := by
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  have hk0 : (0 : ℚ) < k := lt_trans (one_div_pos.2 hε) hk
  have hkpos : 0 < k := Nat.cast_pos.1 hk0
  have hkε : 1 < (k : ℚ) * ε := (div_lt_iff₀ hε).1 hk
  exact ⟨k, hkpos, fun i a b => approx_close k hkpos ε hkε i a b, fun i => det_ne k hkpos i,
    fun u v c _ h => words_eq k hkpos (fun i => det_ne k hkpos i) u v c h⟩
