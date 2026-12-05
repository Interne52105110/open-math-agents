import OMAStatements.S_mo_474873
import Mathlib

/-!
Forward: conjugate the units `1 ⊗ e_ab` back by the unitary. Converse: the projection `E₀₀` has
trace `d` (all `E_aa` have the same trace and sum to `1`), so diagonalising it gives an isometry
`V` with `d` orthonormal columns in its range. The columns `E_a0 V` form a unitary `W`, and
`Wᴴ A W` is `(Vᴴ A V) ⊗ 1` because `A` commutes with the units.
-/

open scoped Kronecker in
open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_474873.main := by
  intro d m N A hd hm hAh
  constructor
  · rintro ⟨U, hU1, hU2, B, -, hB⟩
    obtain ⟨K, hK⟩ : ∃ K : Fin m → Fin m → Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ,
        ∀ a b, K a b = (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Matrix.single a b (1 : ℂ) :=
      ⟨_, fun _ _ => rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : Fin m → Fin m → Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ,
        ∀ a b, E a b = Uᴴ * K a b * U := ⟨_, fun _ _ => rfl⟩
    have hB' : ∀ i, U * A i * Uᴴ = B i ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) := hB
    have hA : ∀ i, A i = Uᴴ * (B i ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) * U := by
      intro i
      rw [← hB' i, show Uᴴ * (U * A i * Uᴴ) * U = (Uᴴ * U) * A i * (Uᴴ * U) by
        simp only [Matrix.mul_assoc], hU2, Matrix.one_mul, Matrix.mul_one]
    have hsingleH : ∀ a b : Fin m, (Matrix.single a b (1 : ℂ))ᴴ = Matrix.single b a 1 := by
      intro a b
      ext x y
      simp only [Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply]
      split_ifs <;> simp_all
    refine ⟨E, ?_, ?_, ?_, ?_⟩
    · intro a b c e
      have hKK : K a b * K c e = if b = c then K a e else 0 := by
        simp only [hK]
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
        split_ifs with h
        · rw [h, Matrix.single_mul_single_same, mul_one]
        · rw [Matrix.single_mul_single_of_ne (h := h), Matrix.kronecker_zero]
      rw [hE, hE, show Uᴴ * K a b * U * (Uᴴ * K c e * U) = Uᴴ * (K a b * (U * Uᴴ) * K c e) * U by
        simp only [Matrix.mul_assoc], hU1, Matrix.mul_one, hKK]
      split_ifs
      · rw [hE]
      · rw [Matrix.mul_zero, Matrix.zero_mul]
    · intro a b
      simp only [hE, hK]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hsingleH, Matrix.mul_assoc]
    · have hsumK : ∑ a, K a a = 1 := by
        simp only [hK]
        calc ∑ a, (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ Matrix.single a a (1 : ℂ)
            = (1 : Matrix (Fin d) (Fin d) ℂ) ⊗ₖ (∑ a, Matrix.single a a (1 : ℂ)) := by
              ext ⟨i, a⟩ ⟨j, b⟩
              simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.mul_sum]
          _ = 1 := by rw [Matrix.sum_single_one, Matrix.one_kronecker_one]
      simp only [hE, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hsumK, Matrix.mul_one, hU2]
    · intro i a b
      obtain ⟨BB, hBB⟩ : ∃ BB : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ,
          BB = B i ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ) := ⟨_, rfl⟩
      have hc : K a b * BB = BB * K a b := by
        rw [hK, hBB]
        simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      rw [hE, hA i, ← hBB, show Uᴴ * K a b * U * (Uᴴ * BB * U)
          = Uᴴ * (K a b * (U * Uᴴ) * BB) * U by simp only [Matrix.mul_assoc],
        show Uᴴ * BB * U * (Uᴴ * K a b * U)
          = Uᴴ * (BB * (U * Uᴴ) * K a b) * U by simp only [Matrix.mul_assoc],
        hU1, Matrix.mul_one, Matrix.mul_one, hc]
  · rintro ⟨E, hEmul, hEadj, hEsum, hEcomm⟩
    obtain ⟨o, -⟩ : ∃ o : Fin m, o = ⟨0, hm⟩ := ⟨_, rfl⟩
    have hFF : E o o * E o o = E o o := by rw [hEmul, if_pos rfl]
    have hFh : (E o o).IsHermitian := hEadj o o
    have htr : (E o o).trace = d := by
      have h1 : ∀ a, (E a a).trace = (E o o).trace := by
        intro a
        have e1 : E a o * E o a = E a a := by rw [hEmul, if_pos rfl]
        have e2 : E o a * E a o = E o o := by rw [hEmul, if_pos rfl]
        rw [← e1, Matrix.trace_mul_comm, e2]
      have h2 : ∑ a, (E a a).trace = (d * m : ℂ) := by
        rw [← Matrix.trace_sum, hEsum, Matrix.trace_one]
        simp
      rw [Finset.sum_congr rfl (fun a _ => h1 a), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h2
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      exact mul_left_cancel₀ hm' (h2.trans (mul_comm _ _))
    obtain ⟨Y, c, hY1, hY2, hYD⟩ : ∃ (Y : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ)
        (c : Fin d × Fin m → ℂ), Yᴴ * Y = 1 ∧ Y * Yᴴ = 1 ∧ Yᴴ * E o o * Y = Matrix.diagonal c := by
      refine ⟨(hFh.eigenvectorUnitary : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ),
        RCLike.ofReal ∘ hFh.eigenvalues, ?_, ?_, ?_⟩
      · have h := Unitary.coe_star_mul_self hFh.eigenvectorUnitary
        rwa [Matrix.star_eq_conjTranspose] at h
      · have h := Unitary.coe_mul_star_self hFh.eigenvectorUnitary
        rwa [Unitary.coe_star, Matrix.star_eq_conjTranspose] at h
      · have h := hFh.conjStarAlgAut_star_eigenvectorUnitary
        rw [Unitary.conjStarAlgAut_apply] at h
        simpa [Matrix.star_eq_conjTranspose] using h
    have hcc : ∀ j, c j * c j = c j := by
      have hDD : Matrix.diagonal c * Matrix.diagonal c = Matrix.diagonal c := by
        rw [← hYD, show Yᴴ * E o o * Y * (Yᴴ * E o o * Y) = Yᴴ * (E o o * (Y * Yᴴ) * E o o) * Y by
          simp only [Matrix.mul_assoc], hY2, Matrix.mul_one, hFF]
      intro j
      have := congrFun (congrFun hDD j) j
      simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at this
      exact this
    have hc01 : ∀ j, c j = 0 ∨ c j = 1 := by
      intro j
      have h : c j * (c j - 1) = 0 := by linear_combination hcc j
      rcases mul_eq_zero.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    have hsumc : ∑ j, c j = d := by
      have h0 : (Matrix.diagonal c).trace = ∑ j, c j := by simp [Matrix.trace]
      rw [← h0, ← hYD, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hY2, Matrix.one_mul, htr]
    have hcard : Fintype.card {j // c j = 1} = d := by
      have h : ∑ j, c j = ∑ j, (if c j = 1 then (1 : ℂ) else 0) :=
        Finset.sum_congr rfl (fun j _ => by rcases hc01 j with h | h <;> simp [h])
      rw [Finset.sum_boole] at h
      rw [Fintype.card_subtype]
      exact_mod_cast h.symm.trans hsumc
    obtain e : Fin d ≃ {j // c j = 1} := (Fintype.equivFinOfCardEq hcard).symm
    obtain ⟨V, hVdef⟩ : ∃ V : Matrix (Fin d × Fin m) (Fin d) ℂ,
        V = Y.submatrix id (fun k => (e k).val) := ⟨_, rfl⟩
    have hV1 : Vᴴ * V = 1 := by
      ext k l
      have h : (Vᴴ * V) k l = (Yᴴ * Y) (e k).val (e l).val := by
        subst hVdef
        rfl
      rw [h, hY1]
      by_cases hkl : k = l
      · subst hkl
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      · rw [Matrix.one_apply_ne hkl,
          Matrix.one_apply_ne (fun h' => hkl (e.injective (Subtype.val_injective h')))]
    have hFV : E o o * V = V := by
      have hFY : E o o * Y = Y * Matrix.diagonal c := by
        rw [← hYD, show Y * (Yᴴ * E o o * Y) = (Y * Yᴴ) * E o o * Y by
          simp only [Matrix.mul_assoc], hY2, Matrix.one_mul]
      ext i k
      have h : (E o o * V) i k = (E o o * Y) i (e k).val := by
        subst hVdef
        rfl
      rw [h, hFY, Matrix.mul_diagonal, (e k).property, mul_one]
      subst hVdef
      rfl
    have hG : ∀ a b, (E a o * V)ᴴ * (E b o * V) = if a = b then 1 else 0 := by
      intro a b
      rw [Matrix.conjTranspose_mul, hEadj, show Vᴴ * E o a * (E b o * V)
          = Vᴴ * (E o a * E b o) * V by simp only [Matrix.mul_assoc], hEmul]
      split_ifs
      · rw [Matrix.mul_assoc, hFV, hV1]
      · rw [Matrix.mul_zero, Matrix.zero_mul]
    have hGA : ∀ i a b, (E a o * V)ᴴ * A i * (E b o * V)
        = if a = b then Vᴴ * A i * V else 0 := by
      intro i a b
      rw [Matrix.conjTranspose_mul, hEadj, show Vᴴ * E o a * A i * (E b o * V)
          = Vᴴ * (E o a * A i) * E b o * V by simp only [Matrix.mul_assoc], hEcomm,
        show Vᴴ * (A i * E o a) * E b o * V = Vᴴ * A i * (E o a * E b o) * V by
          simp only [Matrix.mul_assoc], hEmul]
      split_ifs
      · rw [Matrix.mul_assoc, hFV]
      · rw [Matrix.mul_zero, Matrix.zero_mul]
    obtain ⟨W, hWdef⟩ : ∃ W : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ,
        W = Matrix.of fun i p => (E p.2 o * V) i p.1 := ⟨_, rfl⟩
    have hWW : Wᴴ * W = 1 := by
      ext ⟨k, a⟩ ⟨l, b⟩
      have h : (Wᴴ * W) (k, a) (l, b) = ((E a o * V)ᴴ * (E b o * V)) k l := by
        subst hWdef
        rfl
      rw [h, hG]
      by_cases hab : a = b
      · subst hab
        by_cases hkl : k = l
        · subst hkl
          rw [if_pos rfl, Matrix.one_apply_eq, Matrix.one_apply_eq]
        · rw [if_pos rfl, Matrix.one_apply_ne hkl,
            Matrix.one_apply_ne (fun h' => hkl (Prod.mk.inj h').1)]
      · rw [if_neg hab, Matrix.zero_apply, Matrix.one_apply_ne (fun h' => hab (Prod.mk.inj h').2)]
    obtain ⟨B, hBdef⟩ : ∃ B : Fin N → Matrix (Fin d) (Fin d) ℂ, ∀ i, B i = Vᴴ * A i * V :=
      ⟨_, fun _ => rfl⟩
    refine ⟨Wᴴ, by rw [Matrix.conjTranspose_conjTranspose]; exact hWW,
      by rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hWW, B,
      fun i => ?_, fun i => ?_⟩
    · rw [hBdef, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hAh i, Matrix.mul_assoc]
    · rw [Matrix.conjTranspose_conjTranspose]
      ext ⟨k, a⟩ ⟨l, b⟩
      have h : (Wᴴ * A i * W) (k, a) (l, b) = ((E a o * V)ᴴ * A i * (E b o * V)) k l := by
        subst hWdef
        rfl
      rw [h, hGA, show Matrix.kronecker (B i) (1 : Matrix (Fin m) (Fin m) ℂ) (k, a) (l, b)
        = B i k l * (1 : Matrix (Fin m) (Fin m) ℂ) a b from rfl, hBdef]
      by_cases hab : a = b
      · subst hab
        rw [if_pos rfl, Matrix.one_apply_eq, mul_one]
      · rw [if_neg hab, Matrix.one_apply_ne hab, mul_zero, Matrix.zero_apply]
