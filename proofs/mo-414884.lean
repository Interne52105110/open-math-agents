import OMAStatements.S_mo_414884
import Mathlib

/-!
Project the evaluated square onto each form degree on homogeneous inputs.
Only one coefficient can survive. Split the outer pairs off its convolution
to recover the displayed equations.
-/

open OMA.S_mo_414884 in
open Polynomial DirectSum in
theorem OMA.solution : type_of% @OMA.S_mo_414884.main := by
  intro V inst modV P hp
  let Q := P * P
  have he : total V P * total V P = Q.eval 1 := by
    exact (eval₂_mul_noncomm (RingHom.id _) 1 (p := P) (q := P)
      (fun _ => Commute.one_right _)).symm
  rw [he]
  have sep : Q.eval 1 = 0 ↔ ∀ n, Q.coeff n = 0 := by
    constructor
    · intro h n
      apply DirectSum.linearMap_ext
      intro b
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearMap.zero_apply]
      apply DirectSum.ext_component ℝ
      intro c
      rw [map_zero]
      have off (i : ℕ) (hi : b.1 + i ≠ c.1) :
          component ℝ _ V c (Q.coeff i (lof ℝ _ V b x)) = 0 := by
        unfold Q
        rw [coeff_mul, LinearMap.sum_apply, map_sum]
        apply Finset.sum_eq_zero
        rintro ⟨j,k⟩ hj
        have hjk : j + k = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
        obtain ⟨y,hy⟩ := hp k b x
        obtain ⟨z,hz⟩ := hp j _ y
        have hn : shift (shift b k (1 - k)) j (1 - j) ≠ c := by
          intro e
          apply hi
          have e' := congrArg Prod.fst e
          simp only [shift] at e'
          omega
        rw [Module.End.mul_apply, hy, hz, component.of, dif_neg hn]
      by_cases hn : b.1 + n = c.1
      · rw [eval_eq_sum, Polynomial.sum] at h
        simp only [one_pow, mul_one] at h
        have hh := congrArg (fun T : Operator V => component ℝ _ V c (T (lof ℝ _ V b x))) h
        simp only [LinearMap.sum_apply, map_sum, LinearMap.zero_apply, map_zero] at hh
        rw [Finset.sum_eq_single n] at hh
        · exact hh
        · intro i _ hne
          exact off i (by omega)
        · intro hn'
          rw [notMem_support_iff.mp hn', LinearMap.zero_apply, map_zero]
      · exact off n hn
    · intro h
      have hz : Q = 0 := Polynomial.ext fun n => (h n).trans (coeff_zero n).symm
      rw [hz, eval_zero]
  rw [sep]
  unfold ComponentEquations
  dsimp only
  have split (n : ℕ) : Q.coeff (n+4) =
      P.coeff 0 * P.coeff (n+4) + P.coeff (n+4) * P.coeff 0 +
      (P.coeff 1 * P.coeff (n+3) + P.coeff (n+3) * P.coeff 1) +
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
        P.coeff (p.1+2) * P.coeff (p.2+2) := by
    unfold Q
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ',
      Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
    simp only [add_assoc]
    rfl
  have h0 : Q.coeff 0 = P.coeff 0 * P.coeff 0 := by simp [Q]
  have h1 : Q.coeff 1 = P.coeff 0 * P.coeff 1 + P.coeff 1 * P.coeff 0 := by
    simp [Q, coeff_mul, Finset.Nat.sum_antidiagonal_succ]
  have h2 : Q.coeff 2 = P.coeff 0 * P.coeff 2 + P.coeff 2 * P.coeff 0 +
      P.coeff 1 * P.coeff 1 := by
    rw [show Q = P * P from rfl, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ']
    simp [add_assoc]
  have h3 : Q.coeff 3 = P.coeff 0 * P.coeff 3 + P.coeff 3 * P.coeff 0 +
      (P.coeff 1 * P.coeff 2 + P.coeff 2 * P.coeff 1) := by
    rw [show Q = P * P from rfl, coeff_mul, Finset.Nat.sum_antidiagonal_succ,
      Finset.Nat.sum_antidiagonal_succ', Finset.Nat.sum_antidiagonal_succ]
    simp [add_assoc]
  simp only [← h0, ← h1, ← h2, ← h3, ← split]
  constructor
  · intro h
    exact ⟨h _, h _, h _, h _, fun _ => h _⟩
  · rintro ⟨a,b,c,d,e⟩ (_|_|_|_|n)
    · exact a
    · exact b
    · exact c
    · exact d
    · exact e n
