import OMAStatements.S_mo_48219
import Mathlib

/-!
Cancel the invertible commutation factors at degree zero.
For the twisted Jacobi identity collect all scalar actions and use the cocycle twice.
-/

open OMA.S_mo_48219 in
theorem OMA.solution : type_of% @OMA.S_mo_48219.main := by
  rintro k Γ L _ _ _ _ H e b ⟨hl,hr,hi⟩ ⟨hs,_,_,bl,br,hb,sk,jac⟩
  have zero (a : Γ) : e 0 a = 1 ∧ e a 0 = 1 := by
    have h := hl 0 0 a
    rw [zero_add] at h
    have g := hi 0 a
    have f := hr a 0 0
    rw [zero_add] at f
    constructor <;> grind
  have swap (s t : Γ → Γ → k) (h : ∀ a b, s a b * t a b = 1) (a c : Γ) :
      twistedFactor e s t a c * twistedFactor e s t c a = 1 := by
    unfold twistedFactor
    calc
      _ = e a c * e c a * (s a c * t a c) * (s c a * t c a) := by ring
      _ = 1 := by rw [hi, h, h, one_mul, one_mul]
  refine ⟨⟨zero, fun a => hi a a, ?_⟩, ?_, ?_, ?_⟩
  · intro a c
    rw [hl, hr, hr]
    have := hi a c
    grind
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x y u v
      simpa using hb _ _ _ _ u v
    · intro x y u v
      simpa [(zero 0).1] using sk _ _ _ _ u v
    · intro x y z u v _
      simpa [(zero 0).1] using jac _ _ _ _ z u v
    · intro a x y u v
      simpa using hb _ _ _ _ u v
    · intro a x y z u v _
      apply eq_sub_of_add_eq
      simpa [(zero 0).1] using (jac _ _ _ _ z u v).symm
    · intro a c x y z u v _
      simpa [(zero a).1] using jac _ _ _ _ z u v
  · rintro s t ⟨h,hc⟩
    refine ⟨fun a => ?_, swap s t h, ?_, ?_, ?_, ?_⟩
    · rw [twistedFactor, mul_assoc, h, mul_one]
    · exact fun a c x y u v => hs.2.2 _ _ _ (hb a c x y u v)
    · intro a c x y u v
      unfold twistedBr twistedFactor
      rw [sk a c x y u v, smul_neg, smul_smul, smul_smul, mul_assoc _ (t c a),
        mul_comm (t c a), h, mul_one, mul_comm]
    · intro a c d x y z u v _
      unfold twistedBr twistedFactor
      rw [br, bl, br, jac a c x y z u v]
      rw [smul_smul, smul_add]
      simp only [smul_smul]
      have h₁ := hc a c d
      have h₂ := hc c a d
      rw [add_comm c a] at h₂
      have h₃ := h c a
      rw [← h₁, mul_comm (s a c) (s (a + c) d)]
      have eq : s (a + c) d * s a c * e a c =
          e a c * s a c * t c a * (s c (a + d) * s a d) := by
        rw [← h₂]
        calc
          _ = s (a + c) d * s a c * e a c * (s c a * t c a) := by rw [h₃, mul_one]
          _ = _ := by ring
      rw [eq]
    · intro hn a x v
      rw [twistedBr, hn, one_smul]
  · intro s t l r h
    have unique (x y z : k) (p : x * y = 1) (q : x * z = 1) : y = z := by grind
    refine ⟨⟨h, ?_⟩, ?_, ?_, swap s t h⟩
    · intro a c d
      rw [l, r]
      ring
    · intro a c d
      have eq : t d (a + c) = t d a * t d c := by
        apply unique _ _ _ (h d (a + c))
        rw [r, mul_mul_mul_comm, h, h, one_mul]
      unfold twistedFactor
      rw [hl, l, eq]
      ring
    · intro a c d
      have eq : t (c + d) a = t c a * t d a := by
        apply unique _ _ _ (h (c + d) a)
        rw [l, mul_mul_mul_comm, h, h, one_mul]
      unfold twistedFactor
      rw [hr, r, eq]
      ring
