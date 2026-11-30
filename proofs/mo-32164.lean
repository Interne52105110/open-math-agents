import OMAStatements.S_mo_32164

/-!
Write `ε` for the diagonal of `J`, and for a vector `v` put `w = ε v`, `q(v) = ∑ ε v²`,
`M_v = v wᵀ`. When `q(v) ≠ 0`, the reflection `R_v = 1 - (2 / q(v)) M_v` belongs to `O(m,n)`.

Let `A` commute with `O(m,n)`. Then `A` commutes with `M_v` whenever `q(v) ≠ 0`.

* `v = e_k`: the entry `(i, k)` of `A M_v = M_v A` gives `A i k = 0` for `i ≠ k`.
* `v = e_i + 2 e_j` (`q(v) = ε_i + 4 ε_j ≠ 0`): the entry `(i, j)` gives `A i i = A j j`.

So `A = c • 1`, and `Aᵀ J A = J` forces `c² = 1`. Conversely `1` and `-1` are central
elements of `O(m,n)`, and they differ as soon as there is an index.
-/

open OMA.S_mo_32164

namespace MO32164

variable {m n : ℕ}

/-- The diagonal of `J`. -/
def ε (m n : ℕ) : Fin m ⊕ Fin n → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

theorem J_eq : J m n = Matrix.diagonal (ε m n) := rfl

theorem ε_ne (i : Fin m ⊕ Fin n) : ε m n i ≠ 0 := by
  rcases i with a | a <;> norm_num [ε]

/-- `w = ε v`. -/
def w (v : Fin m ⊕ Fin n → ℝ) : Fin m ⊕ Fin n → ℝ := fun i => ε m n i * v i

/-- The quadratic form. -/
def q (v : Fin m ⊕ Fin n → ℝ) : ℝ := ∑ x, w v x * v x

/-- `M = v wᵀ`. -/
def M (v : Fin m ⊕ Fin n → ℝ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.of fun i j => v i * w v j

/-- `W = w wᵀ`. -/
def W (v : Fin m ⊕ Fin n → ℝ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  Matrix.of fun i j => w v i * w v j

theorem JM (v : Fin m ⊕ Fin n → ℝ) : J m n * M v = W v := by
  ext i j
  rw [J_eq, Matrix.diagonal_mul]
  simp only [M, W, Matrix.of_apply, w]
  ring

theorem MtJ (v : Fin m ⊕ Fin n → ℝ) : (M v).transpose * J m n = W v := by
  ext i j
  rw [J_eq, Matrix.mul_diagonal]
  simp only [M, W, Matrix.of_apply, w, Matrix.transpose_apply]
  ring

theorem WM (v : Fin m ⊕ Fin n → ℝ) : W v * M v = q v • W v := by
  ext i j
  simp only [Matrix.mul_apply, W, M, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, q]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

/-- The reflection along `v`. -/
noncomputable def R (v : Fin m ⊕ Fin n → ℝ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  1 - (2 / q v) • M v

theorem R_orth (v : Fin m ⊕ Fin n → ℝ) (hq : q v ≠ 0) : IsOrth m n (R v) := by
  unfold IsOrth R
  have h1 : (1 - (2 / q v) • M v).transpose * J m n = J m n - (2 / q v) • W v := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, Matrix.sub_mul,
      Matrix.one_mul, Matrix.smul_mul, MtJ]
  rw [h1, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul, JM, Matrix.smul_mul,
    Matrix.mul_smul, WM]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

theorem AM_apply (A : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) (v : Fin m ⊕ Fin n → ℝ)
    (i j : Fin m ⊕ Fin n) : (A * M v) i j = (∑ x, A i x * v x) * w v j := by
  simp only [Matrix.mul_apply, M, Matrix.of_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

theorem MA_apply (A : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) (v : Fin m ⊕ Fin n → ℝ)
    (i j : Fin m ⊕ Fin n) : (M v * A) i j = v i * ∑ x, w v x * A x j := by
  simp only [Matrix.mul_apply, M, Matrix.of_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  ring

theorem comm_M {A : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ}
    (hc : ∀ B, IsOrth m n B → A * B = B * A) (v : Fin m ⊕ Fin n → ℝ) (hq : q v ≠ 0) :
    A * M v = M v * A := by
  have h := hc (R v) (R_orth v hq)
  unfold R at h
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.smul_mul, sub_right_inj] at h
  exact smul_right_injective _ (div_ne_zero two_ne_zero hq) h

/-- The basis vector `e_k`. -/
def sv (k : Fin m ⊕ Fin n) : Fin m ⊕ Fin n → ℝ := fun x => if x = k then 1 else 0

theorem sv_self (k : Fin m ⊕ Fin n) : sv k k = 1 := if_pos rfl

theorem sv_ne (k x : Fin m ⊕ Fin n) (h : x ≠ k) : sv k x = 0 := if_neg h

theorem q_sv (k : Fin m ⊕ Fin n) : q (sv k) = ε m n k := by
  unfold q
  rw [Fintype.sum_eq_single k (fun x hx => by rw [sv_ne k x hx, mul_zero])]
  unfold w
  rw [sv_self, mul_one, mul_one]

theorem offdiag_zero {A : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ}
    (hc : ∀ B, IsOrth m n B → A * B = B * A) (i k : Fin m ⊕ Fin n) (hik : i ≠ k) :
    A i k = 0 := by
  have h := Matrix.ext_iff.mpr (comm_M hc (sv k) (by rw [q_sv]; exact ε_ne k)) i k
  rw [AM_apply, MA_apply] at h
  have h1 : ∑ x, A i x * sv k x = A i k := by
    rw [Fintype.sum_eq_single k (fun x hx => by rw [sv_ne k x hx, mul_zero]), sv_self, mul_one]
  have h3 : w (sv k) k = ε m n k := by
    unfold w
    rw [sv_self, mul_one]
  rw [h1, sv_ne k i hik, zero_mul, h3] at h
  exact (mul_eq_zero.mp h).resolve_right (ε_ne k)

/-- The vector `e_i + 2 e_j`. -/
def vv (i j : Fin m ⊕ Fin n) : Fin m ⊕ Fin n → ℝ :=
  fun x => if x = i then 1 else if x = j then 2 else 0

theorem vv_i (i j : Fin m ⊕ Fin n) : vv i j i = 1 := if_pos rfl

theorem vv_j (i j : Fin m ⊕ Fin n) (hij : i ≠ j) : vv i j j = 2 := by
  unfold vv
  rw [if_neg hij.symm, if_pos rfl]

theorem vv_other (i j x : Fin m ⊕ Fin n) (hi : x ≠ i) (hj : x ≠ j) : vv i j x = 0 := by
  unfold vv
  rw [if_neg hi, if_neg hj]

theorem q_vv (i j : Fin m ⊕ Fin n) (hij : i ≠ j) :
    q (vv i j) = ε m n i + 4 * ε m n j := by
  unfold q
  rw [Fintype.sum_eq_add i j hij]
  · unfold w
    rw [vv_i, vv_j i j hij]
    ring
  · rintro x ⟨hi, hj⟩
    rw [vv_other i j x hi hj, mul_zero]

theorem q_vv_ne (i j : Fin m ⊕ Fin n) (hij : i ≠ j) : q (vv i j) ≠ 0 := by
  rw [q_vv i j hij]
  rcases i with a | a <;> rcases j with b | b <;> norm_num [ε]

theorem diag_eq {A : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ}
    (hc : ∀ B, IsOrth m n B → A * B = B * A) (i j : Fin m ⊕ Fin n) (hij : i ≠ j) :
    A i i = A j j := by
  have hd := offdiag_zero hc
  have h := Matrix.ext_iff.mpr (comm_M hc (vv i j) (q_vv_ne i j hij)) i j
  rw [AM_apply, MA_apply] at h
  have h1 : ∑ x, A i x * vv i j x = A i i := by
    rw [Fintype.sum_eq_single i (fun x hx => by rw [hd i x (Ne.symm hx), zero_mul]), vv_i,
      mul_one]
  have h2 : ∑ x, w (vv i j) x * A x j = w (vv i j) j * A j j :=
    Fintype.sum_eq_single j (fun x hx => by rw [hd x j hx, mul_zero])
  have h3 : w (vv i j) j = ε m n j * 2 := by
    unfold w
    rw [vv_j i j hij]
  rw [h1, h2, h3, vv_i, one_mul] at h
  have h4 : (A i i - A j j) * (ε m n j * 2) = 0 := by linear_combination h
  have h5 := (mul_eq_zero.mp h4).resolve_right (mul_ne_zero (ε_ne j) two_ne_zero)
  linarith

theorem scalar_orth (c : ℝ) (i₀ : Fin m ⊕ Fin n)
    (h : IsOrth m n (c • (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ))) :
    c = 1 ∨ c = -1 := by
  unfold IsOrth at h
  rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_smul, Matrix.mul_one] at h
  have h' := Matrix.ext_iff.mpr h i₀ i₀
  rw [Matrix.smul_apply, Matrix.smul_apply, J_eq, Matrix.diagonal_apply_eq, smul_eq_mul,
    smul_eq_mul] at h'
  have h3 : (c * c - 1) * ε m n i₀ = 0 := by linear_combination h'
  have h4 : c * c - 1 = 0 := (mul_eq_zero.mp h3).resolve_right (ε_ne i₀)
  have h5 : (c - 1) * (c + 1) = 0 := by linear_combination h4
  rcases mul_eq_zero.mp h5 with h6 | h6
  · left
    linarith
  · right
    linarith

theorem exists_index (h : 1 ≤ m + n) : Nonempty (Fin m ⊕ Fin n) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · exact ⟨Sum.inr ⟨0, by omega⟩⟩
  · exact ⟨Sum.inl ⟨0, hm⟩⟩

end MO32164

open MO32164 in
theorem OMA.solution : type_of% @OMA.S_mo_32164.main := by
  intro m n hmn
  obtain ⟨i₀⟩ := exists_index hmn
  refine ⟨?_, ?_⟩
  · ext A
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hA, hc⟩
      have hAeq : A = (A i₀ i₀) • (1 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ) := by
        ext i j
        rw [Matrix.smul_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij
          rw [Matrix.one_apply_eq, mul_one]
          by_cases hi : i = i₀
          · rw [hi]
          · exact diag_eq hc i i₀ hi
        · rw [Matrix.one_apply_ne hij, mul_zero]
          exact offdiag_zero hc i j hij
      rw [hAeq] at hA
      rcases scalar_orth _ i₀ hA with h1 | h1
      · left
        rw [hAeq, h1, one_smul]
      · right
        rw [hAeq, h1, neg_smul, one_smul]
    · rintro (rfl | rfl)
      · exact ⟨by simp [IsOrth], fun B _ => by rw [one_mul, mul_one]⟩
      · exact ⟨by simp [IsOrth], fun B _ => by simp⟩
  · intro h
    have h' := Matrix.ext_iff.mpr h i₀ i₀
    rw [Matrix.neg_apply, Matrix.one_apply_eq] at h'
    norm_num at h'
