import OMAStatements.S_mo_431086
import Mathlib

/-!
Solve the two triangular equations and check the small characteristics directly.
Alternate associativity for Jacobi. Conversely use the half bracket and symmetrized triple brackets.
-/

open OMA.S_mo_431086 in
theorem OMA.solution : type_of% @OMA.S_mo_431086.main := by
  refine ⟨?_, ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩, ?_, ?_⟩
  · rintro R _ ⟨a, ha⟩ ⟨b, hb⟩ F
    let x := -a * F.a
    let y := -b * (F.b + 2 * F.a * x)
    have h : F.a + 2 * x = 0 := by
      unfold x
      linear_combination -F.a * ha
    have k : F.b + 2 * F.a * x + 3 * y = 0 := by
      unfold y
      linear_combination -(F.b + 2 * F.a * x) * hb
    refine ⟨x, y, ⟨⟨1, by simp⟩, by rw [one_mul]; exact h, by rw [one_mul]; exact k⟩, ?_⟩
    rintro u v ⟨_, hu, hv⟩
    rw [one_mul] at hu hv
    have e : u = x := by linear_combination a * hu - a * h - (u - x) * ha
    subst u
    exact ⟨rfl, by linear_combination b * hv - b * k - (v - y) * hb⟩
  · rintro ⟨u, x, y, ⟨v, h⟩, k, _⟩
    simp [multFGL3, show (2 : F2) = 0 from rfl] at k
    subst u
    rw [zero_mul] at h
    exact (by decide : (0 : F2) ≠ 1) h
  · rintro ⟨u, x, y, ⟨v, h⟩, _, k⟩
    simp [cubicF3FGL3, show (3 : F3) = 0 from rfl] at k
    subst u
    rw [zero_mul] at h
    exact (by decide : (0 : F3) ≠ 1) h
  · intro V _ F
    have l (x y z : V) : fglBracket F (x + y) z = fglBracket F x z + fglBracket F y z := by
      unfold fglBracket
      rw [F.B_add_left, F.B_add_right]
      abel
    refine ⟨l, ?_, fun x => sub_self _, ?_, ?_, ?_⟩
    · intros
      unfold fglBracket
      rw [F.B_add_left, F.B_add_right]
      abel
    · intros
      unfold fglBracket
      abel
    · intro x y z
      have e (a b c : V) : fglBracket F (a-b) c = fglBracket F a c - fglBracket F b c := by
        rw [eq_sub_iff_add_eq, ← l, sub_add_cancel]
      have t (a b c : V) : fglBracket F (F.B a b) c =
          F.P12 a b c - F.P21 a b c + F.B a (F.B b c) - F.B c (F.B a b) := by
        rw [← F.assoc_111, sub_add_cancel]
        rfl
      have d (a b : V) : fglBracket F a b = F.B a b - F.B b a := rfl
      rw [d x y, d y z, d z x, e, e, e, t, t, t, t, t, t]
      rw [F.P12_symm x y z, F.P12_symm y z x, F.P12_symm z x y,
        F.P21_symm x y z, F.P21_symm y z x, F.P21_symm z x y]
      abel
    · intro G S hs hg x y
      unfold fglBracket
      rw [hg, hg, hs]
      abel
  · rintro R L _ _ _ ⟨a, ha⟩ ⟨b, hb⟩ A
    have sk (x y : L) : A.bracket x y = -A.bracket y x := by
      have h := A.alt (x+y)
      rw [A.add_left, A.add_right, A.add_right, A.alt, A.alt, zero_add, add_zero] at h
      exact eq_neg_of_add_eq_zero_left h
    let T := fun x y z : L => A.bracket (A.bracket x y) z
    have ts (x y z : L) : T y x z = -T x y z := by
      unfold T
      rw [sk y x, ← neg_one_smul R (A.bracket x y), A.smul_left, neg_one_smul]
    have assoc (x y z : L) :
        a • A.bracket (a • A.bracket x y) z - a • A.bracket x (a • A.bracket y z) =
        (a*a*b) • (T x y z + T x z y) - (a*a*b) • (T z x y + T z y x) := by
      rw [A.smul_left, A.smul_right, sk x (A.bracket y z), smul_neg, smul_neg,
        sub_neg_eq_add, ← smul_add, ← smul_add, smul_smul, ← smul_sub, ts y z x, ts z x y]
      have j : T x y z + T y z x = -T z x y := eq_neg_of_add_eq_zero_left (A.jacobi x y z)
      have q : T x y z + -T z x y - (T z x y + -T y z x) =
          (3 : R) • (T x y z + T y z x) := by
        rw [show (3 : R) = 1 + 1 + 1 by ring, add_smul, add_smul, one_smul]
        calc
          _ = (T x y z + T y z x) + -T z x y + -T z x y := by abel
          _ = _ := by rw [j]
      rw [q, smul_smul, mul_assoc (a*a), mul_comm b, hb, mul_one]
    let F : NonCommFGL3 L :=
      ⟨fun x y => a • A.bracket x y, by intros; rw [A.add_left, smul_add],
        by intros; rw [A.add_right, smul_add],
        fun x y z => (a*a*b) • (T z x y + T z y x), by intros; rw [add_comm],
        fun x y z => (a*a*b) • (T x y z + T x z y), by intros; rw [add_comm], assoc⟩
    refine ⟨F, ?_, ?_⟩
    · intro x y
      change a • A.bracket x y - a • A.bracket y x = _
      rw [sk y x, smul_neg, sub_neg_eq_add, ← add_smul, ← two_mul, ha, one_smul]
    · intro h
      simp [F, T, h]
