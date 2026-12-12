import OMAStatements.S_mo_403119
import Mathlib

/-!
The ratio of two refinements is an even character, hence has square one.
On an odd order group such characters are trivial. Raise the diagonal
of the pairing to the inverse of two modulo the group order for existence.
-/

open OMA.S_mo_403119 in
theorem OMA.solution : type_of% @OMA.S_mo_403119.main := by
  intro A _ _ b hb
  obtain ⟨add, sym⟩ := hb
  have zero (f : A → Circle) (hf : ∀ x y, f (x+y) = f x * f y) : f 0 = 1 := by
    apply mul_left_cancel (a := f 0)
    rw [← hf, zero_add, mul_one]
  have tors (f : A → Circle) (hf : ∀ x y, f (x+y) = f x * f y) (x : A) :
      f x ^ Fintype.card A = 1 := by
    have hn (n : ℕ) : f (n • x) = f x ^ n := by
      induction n with
      | zero => rw [zero_smul, pow_zero, zero f hf]
      | succ n ih => rw [succ_nsmul, hf, ih, pow_succ]
    rw [← hn, card_nsmul_eq_zero, zero f hf]
  have form (q : A → Circle) (hq : IsQuadRefinement b q) (x y : A) :
      q (x+y) = b x y * q y * q x := by
    rw [← hq.2.2 x y, mul_assoc _ (q y)⁻¹, inv_mul_cancel, mul_one,
      mul_assoc, inv_mul_cancel, mul_one]
  have ratio : ∀ q r : A → Circle, IsQuadRefinement b q → IsQuadRefinement b r →
      (∀ x y, q (x+y) * (r (x+y))⁻¹ = q x * (r x)⁻¹ * (q y * (r y)⁻¹)) ∧
      (∀ x, (q x * (r x)⁻¹)^2 = 1) := by
    intro q r hq hr
    have hm (x y : A) : q (x+y) * (r (x+y))⁻¹ = q x * (r x)⁻¹ * (q y * (r y)⁻¹) := by
      rw [form q hq, form r hr, mul_inv_rev, mul_inv_rev]
      calc
        _ = (b x y * (b x y)⁻¹) * (q x * (r x)⁻¹ * (q y * (r y)⁻¹)) := by ac_rfl
        _ = _ := by rw [mul_inv_cancel, one_mul]
    refine ⟨hm, fun x => ?_⟩
    have e := hm x (-x)
    rw [add_neg_cancel, hq.1, hr.1, inv_one, one_mul, hq.2.1, hr.2.1] at e
    exact (sq _).trans e.symm
  refine ⟨ratio, ?_, ?_⟩
  · intro q f hq hf hs
    have z := zero f hf
    refine ⟨by simp [hq.1, z], ?_, ?_⟩
    · intro x
      have e := hf x (-x)
      rw [add_neg_cancel, z, ← hs x, sq] at e
      dsimp only
      rw [hq.2.1, (mul_left_cancel e).symm]
    · intro x y
      dsimp only
      rw [hf, mul_inv_rev, mul_inv_rev, ← hq.2.2 x y]
      calc
        _ = (q (x+y) * (q x)⁻¹ * (q y)⁻¹) * (f x * (f x)⁻¹) * (f y * (f y)⁻¹) := by ac_rfl
        _ = _ := by simp
  · rintro ⟨k, hk⟩
    have bz (y : A) := zero (fun x => b x y) (fun x z => add x z y)
    have neg (x y : A) : b (-x) y = (b x y)⁻¹ := by
      apply mul_left_cancel (a := b x y)
      rw [← add, add_neg_cancel, bz, mul_inv_cancel]
    let q := fun x => b x x ^ (k+1)
    have hq : IsQuadRefinement b q := by
      refine ⟨by simp [q, bz], ?_, ?_⟩
      · intro x
        unfold q
        rw [neg, sym x (-x), neg, inv_inv]
      · intro x y
        have t : (b x y * b x y) ^ (k+1) = b x y := by
          rw [← sq, ← pow_mul, show 2*(k+1) = Fintype.card A + 1 by omega, pow_succ,
            tors (fun a => b a y) (fun a c => add a c y) x, one_mul]
        unfold q
        rw [add, sym x (x+y), sym y (x+y), add, add, sym y x,
          show b x x * b x y * (b x y * b y y) = (b x y * b x y) * b x x * b y y by ac_rfl,
          mul_pow, mul_pow, t, mul_right_comm _ (b y y ^ (k+1)),
          mul_assoc (b x y), mul_inv_cancel, mul_one, mul_assoc, mul_inv_cancel, mul_one]
    refine ⟨q, hq, ?_⟩
    intro r hr
    funext x
    obtain ⟨hm, hs⟩ := ratio r q hr hq
    have e := tors (fun a => r a * (q a)⁻¹) hm x
    rw [hk, pow_succ, pow_mul, hs, one_pow, one_mul] at e
    exact mul_inv_eq_one.mp e
