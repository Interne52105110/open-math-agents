import OMAStatements.S_mo_406409
import Mathlib

/-!
Pairing the hypothesis with `v` gives `lam = ∑ i, ⟪v, X i⟫ ^ 2`. Each square is at most 1 by
Cauchy-Schwarz, is at least `t ^ 2` on the set counted by `k`, and at most `t ^ 2` off it.
Splitting the sum over this set and its complement gives both bounds.
-/

theorem OMA.solution : type_of% @OMA.S_mo_406409.main := by
  intro n X v lam t hX hv ht0 _ h
  classical
  have hlam : lam = ∑ i, (inner ℝ v (X i)) ^ 2 := by
    have h1 := congrArg (fun w => inner ℝ v w) h
    simp only [inner_sum, inner_smul_right, real_inner_self_eq_norm_sq, hv] at h1
    rw [one_pow, mul_one] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => (sq _).symm
  have hp : ∀ i, (inner ℝ v (X i)) ^ 2 ≤ 1 := by
    intro i
    have h1 := abs_real_inner_le_norm v (X i)
    rw [hv, hX i, mul_one] at h1
    exact (sq_le_one_iff_abs_le_one _).mpr h1
  have hbig : ∀ i, t ≤ |inner ℝ v (X i)| → t ^ 2 ≤ (inner ℝ v (X i)) ^ 2 := by
    intro i hi
    rw [← sq_abs (inner ℝ v (X i))]
    exact pow_le_pow_left₀ ht0 hi 2
  have hsmall : ∀ i, ¬ t ≤ |inner ℝ v (X i)| → (inner ℝ v (X i)) ^ 2 ≤ t ^ 2 := by
    intro i hi
    rw [← sq_abs (inner ℝ v (X i))]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_of_lt (not_le.mp hi)) 2
  obtain ⟨S, hS⟩ : ∃ S : Finset (Fin n), ∀ i, i ∈ S ↔ t ≤ |inner ℝ v (X i)| :=
    ⟨Finset.univ.filter (fun i => t ≤ |inner ℝ v (X i)|), fun i => by simp⟩
  have hset : {i : Fin n | t ≤ |inner ℝ v (X i)|} = (↑S : Set (Fin n)) :=
    Set.ext fun i => (hS i).symm
  have hsplit : ∑ i ∈ S, (inner ℝ v (X i)) ^ 2 + ∑ i ∈ Sᶜ, (inner ℝ v (X i)) ^ 2
      = ∑ i, (inner ℝ v (X i)) ^ 2 := Finset.sum_add_sum_compl S _
  have hSc : 0 ≤ ∑ i ∈ Sᶜ, (inner ℝ v (X i)) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hc : (S.card : ℝ) + (Sᶜ.card : ℝ) = n := by
    have h1 := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at h1
    exact_mod_cast h1
  have h1 : ∑ i ∈ S, (inner ℝ v (X i)) ^ 2 ≤ (S.card : ℝ) := by
    calc ∑ i ∈ S, (inner ℝ v (X i)) ^ 2 ≤ ∑ _i ∈ S, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => hp i
      _ = (S.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  have h1' : t ^ 2 * (S.card : ℝ) ≤ ∑ i ∈ S, (inner ℝ v (X i)) ^ 2 := by
    calc t ^ 2 * (S.card : ℝ) = ∑ _i ∈ S, t ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ S, (inner ℝ v (X i)) ^ 2 :=
          Finset.sum_le_sum fun i hi => hbig i ((hS i).mp hi)
  have h2 : ∑ i ∈ Sᶜ, (inner ℝ v (X i)) ^ 2 ≤ t ^ 2 * (Sᶜ.card : ℝ) := by
    calc ∑ i ∈ Sᶜ, (inner ℝ v (X i)) ^ 2 ≤ ∑ _i ∈ Sᶜ, t ^ 2 :=
          Finset.sum_le_sum fun i hi =>
            hsmall i (fun hmem => (Finset.mem_compl.mp hi) ((hS i).mpr hmem))
      _ = t ^ 2 * (Sᶜ.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hc' : (n : ℝ) - (S.card : ℝ) = (Sᶜ.card : ℝ) := by linarith
  refine ⟨S.card, by rw [hset, Set.ncard_coe_finset], ?_, ?_⟩
  · linarith
  · rw [hc']
    linarith
