import OMAStatements.S_mo_295406
import Mathlib

/-!
The discriminant is negative since a prime cannot be a square. A scalar relation
would force a positive definite binary form to vanish. Lift four independent elements
through a proposed surjection and compare ranks in the free source.
-/

open OMA.S_mo_295406 in
theorem OMA.solution : type_of% @OMA.S_mo_295406.main := by
  have strict (p : ℕ) (a : ℤ) (hp : Nat.Prime p) (ha : a ^ 2 ≤ 4 * (p : ℤ)) :
      a ^ 2 < 4 * (p : ℤ) := by
    apply lt_of_le_of_ne ha
    intro e
    have ev : a % 2 = 0 := by
      by_contra h
      have u : a = 2 * (a / 2) + 1 := by omega
      have v : (2 * (a / 2) + 1)^2 = 4 * (a / 2 * (a / 2) + a / 2) + 1 := by ring
      rw [← u, e] at v
      omega
    let b := a / 2
    have eb : a = 2 * b := by unfold b; omega
    rw [eb] at e
    have ep : b.natAbs * b.natAbs = p := by
      rw [← Int.natAbs_mul, show b*b = (p : ℤ) by nlinarith, Int.natAbs_natCast]
    rcases (Nat.dvd_prime hp).mp (show b.natAbs ∣ p from ⟨_, ep.symm⟩) with h | h
    · rw [h] at ep
      have := hp.two_le
      omega
    · rw [h] at ep
      nlinarith [hp.two_le]
  have indep {R : Type} [Ring R] [CharZero R] (p : ℕ) (a : ℤ) (π : R)
      (hp : Nat.Prime p) (ha : a ^ 2 ≤ 4 * (p : ℤ))
      (he : π * π - (a : R) * π + (p : R) = 0) :
      (∀ m n : ℤ, (m : R) + (n : R) * π = 0 → m = 0 ∧ n = 0) ∧
        ZLinearIndep4 (nsFrobClasses π) := by
    have rel (m n : ℤ) (h : (m : R) + (n : R) * π = 0) : m = 0 ∧ n = 0 := by
      have eq : m * m + a * n * m + (p : ℤ) * n * n = 0 := by
        apply Int.cast_injective (α := R)
        push_cast
        have h1 : (n : R) * π = -(m : R) := eq_neg_of_add_eq_zero_right h
        have h2 := congrArg (fun x : R => (n : R) * x) he
        change (n : R) * (π * π - (a : R) * π + p) = (n : R) * 0 at h2
        rw [mul_add, mul_sub, mul_zero, ← mul_assoc, h1, ← mul_assoc,
          Int.cast_comm n (a : R), mul_assoc, h1, Int.cast_comm n (p : R)] at h2
        have h3 := congrArg (fun x : R => (n : R) * x) h2
        simp only [mul_add, mul_sub, mul_zero, mul_neg, neg_mul] at h3
        rw [← mul_assoc, Int.cast_comm n (m : R), mul_assoc, h1,
          ← mul_assoc (n : R) (a : R), Int.cast_comm n (a : R), mul_assoc,
          ← mul_assoc (n : R) (p : R), Int.cast_comm n (p : R), mul_assoc (p : R)] at h3
        simpa only [mul_neg, neg_neg, sub_neg_eq_add, mul_assoc] using h3
      by_cases hn : n = 0
      · subst n
        simp at eq
        exact ⟨eq, rfl⟩
      have hpos := mul_pos (sub_pos.mpr (strict p a hp ha)) (sq_pos_of_ne_zero hn)
      nlinarith [sq_nonneg (2*m + a*n)]
    refine ⟨rel, ?_⟩
    intro c h
    have h0 := congrArg Prod.fst h
    have h1 := congrArg (fun z => z.2.1) h
    have h2 := congrArg (fun z => z.2.2) h
    simp [Fin.sum_univ_succ, nsFrobClasses, zsmul_eq_mul] at h0 h1 h2
    have e := rel (c 2) (c 3) h2
    intro i
    fin_cases i
    · exact h0
    · exact h1
    · exact e.1
    · exact e.2
  have rank {M : Type} [AddCommGroup M] (w : Fin 4 → M) (hw : ZLinearIndep4 w) :
      ¬ ∃ φ : (Fin 3 → ℤ) →+ M, Function.Surjective φ := by
    rintro ⟨φ, hs⟩
    choose v hv using fun i => hs (w i)
    have hi : LinearIndependent ℤ v := by
      rw [Fintype.linearIndependent_iff]
      intro c h
      apply hw
      simpa only [map_sum, map_zsmul, hv, map_zero] using congrArg φ h
    have h := hi.fintype_card_le_finrank
    simp at h
  refine ⟨strict, indep, @rank, ?_, ?_, ?_⟩
  · intro R _ _ p a π hp ha he
    exact rank _ (indep p a π hp ha he).2
  · constructor
    · rintro ⟨z, hz⟩
      rw [div_eq_iff (by norm_num : (11 : ℚ) ≠ 0)] at hz
      have h : (-4096 : ℤ) = z * 11 := by exact_mod_cast hz
      omega
    · decide +kernel
  · intro d u v s t h
    constructor
    · exact ⟨d - t, by omega⟩
    · rintro ρ ⟨k, hk⟩
      omega
