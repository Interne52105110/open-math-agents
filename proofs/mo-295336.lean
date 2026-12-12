import OMAStatements.S_mo_295336
import Mathlib

/-!
Elementary algebra.  The parametrization identities are `ring` identities; points at
infinity come from factoring `a^2 - 2 b^2 = (a - s b)(a + s b)` when `s^2 = 2`; the
birational inverse is a field identity checked after clearing denominators; the Pell
sequence satisfies `x^2 - 2 y^2 = 1`, `x ≥ 1`, `y ≥ 0` by induction.
-/

open OMA.S_mo_295336 in
theorem OMA.solution : type_of% @OMA.S_mo_295336.main := by
  have hneg : ∀ (k : Type) [Field k] (s : k), (2 : k) ≠ 0 → s * s = 2 → s * 1 ≠ -s * 1 := by
    intro k _ s h2 hs h1
    have h3 : 2 * s = 0 := by linear_combination h1
    have h4 : s = 0 := (mul_eq_zero.mp h3).resolve_left h2
    rw [h4, mul_zero] at hs
    exact h2 hs.symm
  have hroot : ∀ (k : Type) [Field k] (s a b : k), s * s = 2 → a * a - 2 * (b * b) = 0 →
      a * 1 = s * b ∨ a * 1 = -s * b := by
    intro k _ s a b hs h
    have h' : (a - s * b) * (a + s * b) = 0 := by linear_combination h - (b * b) * hs
    rcases mul_eq_zero.mp h' with h1 | h1
    · left
      linear_combination h1
    · right
      linear_combination h1
  have hstep : ∀ n, pellSeq (n + 1) =
      (3 * (pellSeq n).1 + 4 * (pellSeq n).2, 2 * (pellSeq n).1 + 3 * (pellSeq n).2) :=
    fun n => rfl
  have hP : ∀ n, (pellSeq n).1 * (pellSeq n).1 - 2 * ((pellSeq n).2 * (pellSeq n).2) = 1 ∧
      1 ≤ (pellSeq n).1 ∧ 0 ≤ (pellSeq n).2 := by
    intro n
    induction n with
    | zero => simp [pellSeq]
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [hstep]
      refine ⟨?_, ?_, ?_⟩
      · show (3 * (pellSeq n).1 + 4 * (pellSeq n).2) * (3 * (pellSeq n).1 + 4 * (pellSeq n).2) -
            2 * ((2 * (pellSeq n).1 + 3 * (pellSeq n).2) *
              (2 * (pellSeq n).1 + 3 * (pellSeq n).2)) = 1
        linear_combination h1
      · show 1 ≤ 3 * (pellSeq n).1 + 4 * (pellSeq n).2
        linarith
      · show 0 ≤ 2 * (pellSeq n).1 + 3 * (pellSeq n).2
        linarith
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ u v
    show pellHom (u * u + 2 * (v * v)) (2 * u * v) (u * u - 2 * (v * v)) = 0
    unfold pellHom
    ring
  · intro k _ s h2 hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h
      exact hneg k s h2 hs h.1
    · intro X Y _ h
      have h' : X * X - 2 * (Y * Y) = 0 := by
        unfold pellHom at h
        linear_combination h
      rcases hroot k s X Y hs h' with h1 | h1
      · left
        show X * 1 = s * Y ∧ X * 0 = s * 0 ∧ Y * 0 = 1 * 0
        exact ⟨h1, by ring, by ring⟩
      · right
        show X * 1 = -s * Y ∧ X * 0 = -s * 0 ∧ Y * 0 = 1 * 0
        exact ⟨h1, by ring, by ring⟩
    · intro h
      exact hneg k s h2 hs h
    · intro u v _ h
      have h' : u * u - 2 * (v * v) = 0 := h
      exact hroot k s u v hs h'
  · intro n
    obtain ⟨h1, h2, h3⟩ := hP n
    refine ⟨h1, ?_⟩
    rw [hstep]
    show (pellSeq n).1 < 3 * (pellSeq n).1 + 4 * (pellSeq n).2
    linarith
  · intro R _ u v
    show tacHom (2 * u * v * (u * u - 2 * (v * v))) (2 * u * v * (u * u + 2 * (v * v)))
      ((u * u - 2 * (v * v)) * (u * u - 2 * (v * v))) = 0
    unfold tacHom
    ring
  · intro k _ u v h2 hu hv hD
    have hDD : (u * u - 2 * (v * v)) * (u * u - 2 * (v * v)) ≠ 0 := mul_ne_zero hD hD
    have hI : (u * u - 2 * (v * v)) * (u * u - 2 * (v * v)) *
        ((u * u - 2 * (v * v)) * (u * u - 2 * (v * v)))⁻¹ = 1 := mul_inv_cancel₀ hDD
    have hX : 2 * u * v * (u * u - 2 * (v * v)) *
        ((u * u - 2 * (v * v)) * (u * u - 2 * (v * v)))⁻¹ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h2 hu) hv) hD) (inv_ne_zero hDD)
    have key : (2 * u * v * (u * u + 2 * (v * v)) *
          ((u * u - 2 * (v * v)) * (u * u - 2 * (v * v)))⁻¹ +
        2 * u * v * (u * u - 2 * (v * v)) *
          ((u * u - 2 * (v * v)) * (u * u - 2 * (v * v)))⁻¹) * v =
        u * (2 * u * v * (u * u - 2 * (v * v)) *
          ((u * u - 2 * (v * v)) * (u * u - 2 * (v * v)))⁻¹ *
        (2 * u * v * (u * u - 2 * (v * v)) *
          ((u * u - 2 * (v * v)) * (u * u - 2 * (v * v)))⁻¹)) := by
      linear_combination
        (-(4 * u ^ 3 * v ^ 2 * ((u * u - 2 * (v * v)) * (u * u - 2 * (v * v)))⁻¹)) * hI
    have fin := (div_eq_div_iff (mul_ne_zero hX hX) hv).mpr key
    rw [div_eq_mul_inv, div_eq_mul_inv] at fin
    exact fin
  · intro k _ h2
    constructor
    · unfold tacHom
      ring
    · intro X Y _ h
      have h4 : 2 * X ^ 4 = 0 := by
        unfold tacHom at h
        linear_combination h
      have hX : X = 0 :=
        (pow_eq_zero_iff (n := 4) (by norm_num)).mp ((mul_eq_zero.mp h4).resolve_left h2)
      show X * 1 = 0 * Y ∧ X * 0 = 0 * 0 ∧ Y * 0 = 1 * 0
      rw [hX]
      exact ⟨by ring, by ring, by ring⟩
  · intro k _ s h2 hs
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (s * s - 2 * (1 * 1)) * (s * s - 2 * (1 * 1)) = 0
      linear_combination (s * s - 2 * (1 * 1)) * hs
    · show (-s * -s - 2 * (1 * 1)) * (-s * -s - 2 * (1 * 1)) = 0
      linear_combination (-s * -s - 2 * (1 * 1)) * hs
    · intro h
      exact hneg k s h2 hs h
    · intro u v _ h
      have h' : (u * u - 2 * (v * v)) * (u * u - 2 * (v * v)) = 0 := h
      exact hroot k s u v hs (mul_self_eq_zero.mp h')
  · intro n
    obtain ⟨h1, h2, h3⟩ := hP n
    show (pellSeq n).2 * (pellSeq n).1 * ((pellSeq n).2 * (pellSeq n).1) =
        (pellSeq n).2 * (pellSeq n).2 * (2 * ((pellSeq n).2 * (pellSeq n).2) + 1) ∧
      (pellSeq n).2 < (pellSeq (n + 1)).2
    refine ⟨by linear_combination ((pellSeq n).2 * (pellSeq n).2) * h1, ?_⟩
    rw [hstep]
    show (pellSeq n).2 < 2 * (pellSeq n).1 + 3 * (pellSeq n).2
    linarith
