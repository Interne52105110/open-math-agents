import OMAStatements.S_mo_455317
import Mathlib

/-!
The cube root action has order dividing three. Compute the invariant
dimensions directly and clear the denominators of the conic parametrization
using the product of the two single-point denominators for the quartic.
-/

open OMA.S_mo_455317 in
theorem OMA.solution : type_of% @OMA.S_mo_455317.main := by
  have cube {K : Type} [Field K] (w : K) (h : w ^ 2 + w + 1 = 0) : w ^ 3 = 1 := by
    linear_combination (w - 1) * h
  refine ⟨?_, ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_⟩,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · intro K _ _ I w hi hw
    have hn : I ≠ 0 := by
      intro e
      simp [e] at hi
    have h3 := cube w hw
    have h6 : w ^ 6 = 1 := by rw [show 6 = 3 * 2 by rfl, pow_mul, h3, one_pow]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨x,y⟩ (h : x ^ 6 + y ^ 6 + 1 = 0)
      simp [DiagConic, FermatCurve, mul_pow, h3, h6, ← pow_mul, h]
    · rintro ⟨x,y⟩ (h : x ^ 4 + y ^ 4 + 1 = 0)
      norm_num [DiagConic, FermatCurve, ← pow_mul, h]
    · intro t ht
      have e : I - I * (t ^ 2 - 1) / (t ^ 2 + 1) = 2 * I / (t ^ 2 + 1) := by
        field_simp
        ring
      have ne : 2 * I / (t ^ 2 + 1) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hn) ht
      refine ⟨?_, ?_, ?_⟩
      · simp only [DiagConic, Set.mem_ofPred_eq, conicParam, div_pow, mul_pow, hi]
        field_simp
        ring
      · intro he
        apply ne
        rw [← e, show I * (t ^ 2 - 1) / (t ^ 2 + 1) = I from congrArg Prod.fst he, sub_self]
      · simp only [conicParam, e]
        rw [div_eq_iff ne]
        ring
    · rintro ⟨x,y⟩ (h : x ^ 2 + y ^ 2 + 1 = 0) hp
      have hx : I - x ≠ 0 := by
        intro he
        have ex := sub_eq_zero.mp he
        subst x
        have hy : y ^ 2 = 0 := by linear_combination h - hi
        exact hp (Prod.ext rfl (sq_eq_zero_iff.mp hy))
      have e : (y / (I - x)) ^ 2 + 1 = 2 * I / (I - x) := by
        field_simp
        linear_combination h - hi
      have ne : 2 * I / (I - x) ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hn) hx
      refine ⟨by rw [e]; exact ne, ?_⟩
      · apply Prod.ext
        · simp only [conicParam, e]
          rw [div_eq_iff ne]
          field_simp
          grind
        · simp only [conicParam, e]
          rw [div_eq_iff ne]
          ring
  · intro K _ _ w hw a b p q act hp hq
    have cyc : act (act (act p)) = p := by
      have aux (n : ℕ) (x : K) : w ^ n * (w ^ n * (w ^ n * x)) = x := by
        rw [← mul_assoc, ← mul_assoc, ← pow_two, ← pow_succ, ← pow_mul, Nat.mul_comm,
          pow_mul, cube w hw, one_pow, one_mul]
      exact Prod.ext (aux _ _) (aux _ _)
    rw [hp, hq, hp] at cyc
    exact cyc.symm
  · intro K _ w hw i j hij
    rw [ZMod.natCast_eq_zero_iff] at hij
    refine ⟨by omega, by omega, ?_⟩
    intro x y
    obtain ⟨k,hk⟩ := hij
    calc
      _ = w ^ (i + j + 2) * (x ^ i * y ^ j) := by rw [mul_pow, mul_pow, pow_add, pow_add]; ring
      _ = _ := by rw [hk, pow_mul, hw, one_pow, one_mul]
  · intro K _ w hw i j hij x y
    rw [ZMod.natCast_eq_zero_iff] at hij
    obtain ⟨k,hk⟩ := hij
    calc
      _ = w ^ (i + 2 * j) * w ^ 3 * (x ^ i * y ^ j) := by
        rw [mul_pow, mul_pow, pow_add, pow_mul]
        ring
      _ = _ := by rw [hk, pow_mul, hw, one_pow, one_mul, one_mul]
  · intro K _ _ x y z h g e
    change (z - x) ^ 2 + y ^ 2 = 0 at h
    change (z + x) ^ 2 - y ^ 2 = 0 at g
    change z * x = 0 at e
    have a : z ^ 2 + x ^ 2 = 0 := by linear_combination (h + g) / 2
    have b : y ^ 2 = 0 := by linear_combination h - a + 2 * e
    rcases mul_eq_zero.mp e with rfl | rfl <;> simp_all
  · intro K _ _ I hi p q hp hq
    change p.1 ^ 4 + p.2 ^ 4 + 1 = 0 at hp
    change q.1 ^ 4 + q.2 ^ 4 + 1 = 0 at hq
    simp [enriquesFactor]
    refine ⟨by ring, by linear_combination hp + hq, by linear_combination hp, ?_⟩
    intro t u ht hu h1 h2
    simp only [conicParam, Prod.mk.injEq] at h1 h2
    simp only [mul_pow, h1.1, h1.2, h2.1, h2.2]
    have eq : quarticBranch 0 1 (t + u) (t * u) = (t ^ 2 + 1) * (u ^ 2 + 1) := by
      change (t * u - 1) ^ 2 + (t + u) ^ 2 = _
      ring
    rw [eq]
    change _ = -((t * u + 1) ^ 2 - (t + u) ^ 2) ∧ _ = -(4 * (t * u * 1)) ∧ _
    have cancel (a b : K) :
        I * a / (t ^ 2 + 1) * (I * b / (u ^ 2 + 1)) * ((t ^ 2 + 1) * (u ^ 2 + 1)) =
          -1 * (a * b) := by
      rw [div_mul_div_comm, div_mul_cancel₀ _ (mul_ne_zero ht hu),
        mul_mul_mul_comm I a I b, ← pow_two, hi]
    rw [add_mul _ _ ((t ^ 2 + 1) * (u ^ 2 + 1)),
      add_mul _ _ ((t ^ 2 + 1) * (u ^ 2 + 1)), cancel, cancel]
    exact ⟨by ring, by ring, by ring⟩
