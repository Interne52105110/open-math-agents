import OMAStatements.S_mo_356181
import Mathlib

/-!
(1) A two-sided proper ideal is the unique maximal one-sided ideal iff everything outside it is a
unit (use the principal one-sided ideals `R r` and `r R`). (2) In a commutative ring left and right
linearity agree. (3) The skew dual numbers `ℂ[x; conj]/(x²)`, realised as the subring of matrices
`[[a, b], [0, conj a]]`, with `J = {a = 0}`: `x ↦ x * E₀₁` and `x ↦ E₀₁ * x` are the one-sided
isomorphisms, while a bimodule isomorphism would force `f 1` to be central in `J`, hence zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_356181.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ J hJ hJ1
    constructor
    · intro hmax r hr
      have hL : OMA.S_mo_356181.IsLeftIdeal (fun x : R => ∃ a, x = a * r) :=
        ⟨⟨0, (zero_mul r).symm⟩, fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [ha, hb, add_mul]⟩,
          fun _ ⟨a, ha⟩ => ⟨-a, by rw [ha, neg_mul]⟩,
          fun r' _ ⟨a, ha⟩ => ⟨r' * a, by rw [ha, mul_assoc]⟩⟩
      have hR : OMA.S_mo_356181.IsRightIdeal (fun x : R => ∃ a, x = r * a) :=
        ⟨⟨0, (mul_zero r).symm⟩, fun _ _ ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [ha, hb, mul_add]⟩,
          fun _ ⟨a, ha⟩ => ⟨-a, by rw [ha, mul_neg]⟩,
          fun r' _ ⟨a, ha⟩ => ⟨a * r', by rw [ha, mul_assoc]⟩⟩
      have h1 : ∃ a, (1 : R) = a * r := by
        by_contra h
        exact hr (hmax.2.2.1 _ hL h r ⟨1, (one_mul r).symm⟩)
      have h2 : ∃ b, (1 : R) = r * b := by
        by_contra h
        exact hr (hmax.2.2.2 _ hR h r ⟨1, (mul_one r).symm⟩)
      obtain ⟨a, ha⟩ := h1
      obtain ⟨b, hb⟩ := h2
      have hab : a = b := by
        calc a = a * (r * b) := by rw [← hb, mul_one]
          _ = (a * r) * b := (mul_assoc a r b).symm
          _ = b := by rw [← ha, one_mul]
      exact ⟨b, hb.symm, by rw [← hab]; exact ha.symm⟩
    · intro hu
      refine ⟨hJ, hJ1, ?_, ?_⟩
      · intro I hI hI1 x hx
        by_contra hxJ
        obtain ⟨s, _, hs2⟩ := hu x hxJ
        apply hI1
        have := hI.2.2.2 s x hx
        rwa [hs2] at this
      · intro I hI hI1 x hx
        by_contra hxJ
        obtain ⟨s, hs1, _⟩ := hu x hxJ
        apply hI1
        have := hI.2.2.2 s x hx
        rwa [hs1] at this
  · intro A _ J S f hf
    exact ⟨hf, hf.1, hf.2.1, fun r x => by rw [mul_comm x r, hf.2.2.1, mul_comm],
      hf.2.2.2.1, hf.2.2.2.2⟩
  · obtain ⟨S, hS⟩ : ∃ S : Subring (Matrix (Fin 2) (Fin 2) ℂ), ∀ M, M ∈ S ↔
        (M 1 0 = 0 ∧ M 1 1 = starRingEnd ℂ (M 0 0)) :=
      ⟨{ carrier := {M | M 1 0 = 0 ∧ M 1 1 = starRingEnd ℂ (M 0 0)}
         mul_mem' := by
           rintro M N ⟨hM1, hM2⟩ ⟨hN1, hN2⟩
           exact ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two, hM1, hN1],
             by simp [Matrix.mul_apply, Fin.sum_univ_two, hM1, hN1, hM2, hN2]⟩
         one_mem' := ⟨by simp, by simp⟩
         add_mem' := by
           rintro M N ⟨hM1, hM2⟩ ⟨hN1, hN2⟩
           exact ⟨by simp [hM1, hN1], by simp [hM2, hN2]⟩
         zero_mem' := ⟨by simp, by simp⟩
         neg_mem' := by
           rintro M ⟨hM1, hM2⟩
           exact ⟨by simp [hM1], by simp [hM2]⟩ }, fun _ => Iff.rfl⟩
    have hc : ∀ x : S, x.1 1 0 = 0 ∧ x.1 1 1 = starRingEnd ℂ (x.1 0 0) := fun x => (hS _).1 x.2
    have hext : ∀ x y : S, x.1 0 0 = y.1 0 0 → x.1 0 1 = y.1 0 1 → x = y := by
      intro x y h00 h01
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j
      · exact h00
      · exact h01
      · exact (hc x).1.trans (hc y).1.symm
      · exact (hc x).2.trans ((congrArg (starRingEnd ℂ) h00).trans (hc y).2.symm)
    have hm00 : ∀ x y : S, (x * y).1 0 0 = x.1 0 0 * y.1 0 0 := by
      intro x y
      show (x.1 * y.1) 0 0 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, (hc y).1]
    have hm01 : ∀ x y : S,
        (x * y).1 0 1 = x.1 0 0 * y.1 0 1 + x.1 0 1 * starRingEnd ℂ (y.1 0 0) := by
      intro x y
      show (x.1 * y.1) 0 1 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two, (hc y).2]
    have hmk : ∀ a b : ℂ, ∃ x : S, x.1 0 0 = a ∧ x.1 0 1 = b := by
      intro a b
      exact ⟨⟨!![a, b; 0, starRingEnd ℂ a], (hS _).2 ⟨by simp, by simp⟩⟩, by simp, by simp⟩
    have h100 : (1 : S).1 0 0 = 1 := by
      show (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1
      simp
    have h101 : (1 : S).1 0 1 = 0 := by
      show (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0
      simp
    have hz00 : (0 : S).1 0 0 = 0 := rfl
    have hz01 : (0 : S).1 0 1 = 0 := rfl
    have hinv : ∀ x : S, x.1 0 0 ≠ 0 → ∃ y : S, y * x = 1 ∧ x * y = 1 := by
      intro x hx
      have hcx : starRingEnd ℂ (x.1 0 0) ≠ 0 := (map_ne_zero _).2 hx
      obtain ⟨y, hy0, hy1⟩ := hmk (x.1 0 0)⁻¹
        (-(x.1 0 1 * ((x.1 0 0)⁻¹ * (starRingEnd ℂ (x.1 0 0))⁻¹)))
      refine ⟨y, hext _ _ ?_ ?_, hext _ _ ?_ ?_⟩
      · rw [hm00, h100, hy0, inv_mul_cancel₀ hx]
      · rw [hm01, h101, hy0, hy1]
        linear_combination (-(x.1 0 1 * (x.1 0 0)⁻¹)) * inv_mul_cancel₀ hcx
      · rw [hm00, h100, hy0, mul_inv_cancel₀ hx]
      · rw [hm01, h101, hy0, hy1, map_inv₀]
        linear_combination (-(x.1 0 1 * (starRingEnd ℂ (x.1 0 0))⁻¹)) * mul_inv_cancel₀ hx
    obtain ⟨J, hJ⟩ : ∃ J : S → Prop, ∀ x, J x ↔ x.1 0 0 = 0 := ⟨_, fun _ => Iff.rfl⟩
    have hJ1 : ¬ J 1 := by
      rw [hJ, h100]
      exact one_ne_zero
    have hJ2 : OMA.S_mo_356181.IsTwoSidedIdeal J := by
      refine ⟨⟨(hJ 0).2 hz00, ?_, ?_, ?_⟩, ⟨(hJ 0).2 hz00, ?_, ?_, ?_⟩⟩
      · intro x y hx hy
        rw [hJ] at hx hy ⊢
        show x.1 0 0 + y.1 0 0 = 0
        rw [hx, hy, add_zero]
      · intro x hx
        rw [hJ] at hx ⊢
        show -(x.1 0 0) = 0
        rw [hx, neg_zero]
      · intro r x hx
        rw [hJ] at hx ⊢
        rw [hm00, hx, mul_zero]
      · intro x y hx hy
        rw [hJ] at hx hy ⊢
        show x.1 0 0 + y.1 0 0 = 0
        rw [hx, hy, add_zero]
      · intro x hx
        rw [hJ] at hx ⊢
        show -(x.1 0 0) = 0
        rw [hx, neg_zero]
      · intro r x hx
        rw [hJ] at hx ⊢
        rw [hm00, hx, zero_mul]
    obtain ⟨s0, hs00, hs01⟩ := hmk 0 1
    refine ⟨S, inferInstance, J, ⟨hJ2, hJ1, ?_, ?_⟩, ⟨hJ2, ⟨s0, (hJ s0).2 hs00, ?_⟩, ?_, ?_⟩,
      ⟨fun x => x * s0, ?_⟩, ⟨fun x => s0 * x, ?_⟩, ?_⟩
    · intro I hI hI1 x hx
      rw [hJ]
      by_contra hx0
      obtain ⟨y, hyx, _⟩ := hinv x hx0
      apply hI1
      rw [← hyx]
      exact hI.2.2.2 y x hx
    · intro I hI hI1 x hx
      rw [hJ]
      by_contra hx0
      obtain ⟨y, _, hxy⟩ := hinv x hx0
      apply hI1
      rw [← hxy]
      exact hI.2.2.2 y x hx
    · intro h
      rw [h, hz01] at hs01
      exact zero_ne_one hs01
    · rintro I hI ⟨x, hx, hx0⟩ s hs
      rw [hJ] at hs
      by_cases h : x.1 0 0 = 0
      · have hx01 : x.1 0 1 ≠ 0 := fun h' => hx0 (hext _ _ (h.trans hz00.symm) (h'.trans hz01.symm))
        obtain ⟨r, hr0, hr1⟩ := hmk (s.1 0 1 / x.1 0 1) 0
        have hrx : r * x = s := hext _ _ (by rw [hm00, h, mul_zero, hs])
          (by rw [hm01, hr0, hr1, zero_mul, add_zero, div_mul_cancel₀ _ hx01])
        rw [← hrx]
        exact hI.2.2.2 r x hx
      · obtain ⟨y, hyx, _⟩ := hinv x h
        have h1I : I 1 := by
          rw [← hyx]
          exact hI.2.2.2 y x hx
        rw [← mul_one s]
        exact hI.2.2.2 s 1 h1I
    · rintro I hI ⟨x, hx, hx0⟩ s hs
      rw [hJ] at hs
      by_cases h : x.1 0 0 = 0
      · have hx01 : x.1 0 1 ≠ 0 := fun h' => hx0 (hext _ _ (h.trans hz00.symm) (h'.trans hz01.symm))
        obtain ⟨r, hr0, hr1⟩ := hmk (starRingEnd ℂ (s.1 0 1 / x.1 0 1)) 0
        have hxr : x * r = s := hext _ _ (by rw [hm00, h, zero_mul, hs])
          (by rw [hm01, hr0, hr1, h, zero_mul, zero_add, starRingEnd_self_apply,
            mul_div_cancel₀ _ hx01])
        rw [← hxr]
        exact hI.2.2.2 r x hx
      · obtain ⟨y, _, hxy⟩ := hinv x h
        have h1I : I 1 := by
          rw [← hxy]
          exact hI.2.2.2 y x hx
        rw [← one_mul s]
        exact hI.2.2.2 s 1 h1I
    · refine ⟨fun x => (hJ _).2 (by rw [hm00, hs00, mul_zero]), fun x y => add_mul x y s0,
        fun r x => mul_assoc r x s0, fun x => ?_, fun s hs => ?_⟩
      · rw [hJ]
        constructor
        · intro h
          have h' : (x * s0).1 0 1 = (0 : S).1 0 1 := congrArg (fun z : S => z.1 0 1) h
          rw [hm01, hs00, hs01, map_zero, mul_zero, add_zero, mul_one, hz01] at h'
          exact h'
        · intro h
          exact hext _ _ (by rw [hz00, hm00, hs00, mul_zero])
            (by rw [hz01, hm01, hs00, hs01, map_zero, mul_zero, add_zero, mul_one, h])
      · rw [hJ] at hs
        obtain ⟨x, hx0, hx1⟩ := hmk (s.1 0 1) 0
        exact ⟨x, hext _ _ (by rw [hm00, hs00, mul_zero, hs])
          (by rw [hm01, hs00, hs01, hx0, hx1, mul_one, zero_mul, add_zero])⟩
    · refine ⟨fun x => (hJ _).2 (by rw [hm00, hs00, zero_mul]), fun x y => mul_add s0 x y,
        fun r x => (mul_assoc s0 x r).symm, fun x => ?_, fun s hs => ?_⟩
      · rw [hJ]
        constructor
        · intro h
          have h' : (s0 * x).1 0 1 = (0 : S).1 0 1 := congrArg (fun z : S => z.1 0 1) h
          rw [hm01, hs00, hs01, zero_mul, zero_add, one_mul, hz01, map_eq_zero] at h'
          exact h'
        · intro h
          exact hext _ _ (by rw [hz00, hm00, hs00, zero_mul])
            (by rw [hz01, hm01, hs00, hs01, zero_mul, zero_add, one_mul, h, map_zero])
      · rw [hJ] at hs
        obtain ⟨x, hx0, hx1⟩ := hmk (starRingEnd ℂ (s.1 0 1)) 0
        exact ⟨x, hext _ _ (by rw [hm00, hs00, zero_mul, hs])
          (by rw [hm01, hs00, hs01, hx0, zero_mul, zero_add, one_mul, starRingEnd_self_apply])⟩
    · rintro ⟨f, hfL, hfR⟩
      have hcomm : ∀ r, r * f 1 = f 1 * r := by
        intro r
        rw [← hfL.2.2.1 r 1, ← hfR.2.2.1 r 1, mul_one, one_mul]
      have hJf : (f 1).1 0 0 = 0 := (hJ _).1 (hfL.1 1)
      obtain ⟨r, hr0, hr1⟩ := hmk Complex.I 0
      have e : (r * f 1).1 0 1 = (f 1 * r).1 0 1 := by rw [hcomm r]
      rw [hm01, hm01, hr0, hr1, hJf, zero_mul, add_zero, mul_zero, zero_add, Complex.conj_I] at e
      have h2 : (2 * Complex.I) * (f 1).1 0 1 = 0 := by linear_combination e
      have hf01 : (f 1).1 0 1 = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · exact absurd h (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        · exact h
      have hf1 : f 1 = 0 := hext _ _ (hJf.trans hz00.symm) (hf01.trans hz01.symm)
      exact hJ1 ((hfL.2.2.2.1 1).1 hf1)
