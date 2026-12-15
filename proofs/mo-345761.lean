import OMAStatements.S_mo_345761
import Mathlib

/-!
Project a multiple of a homogeneous generator to each weight.
Use the discriminant equivalence for cusp forms and evaluate the final identities pointwise.
-/

open scoped DirectSum MatrixGroups in
open UpperHalfPlane ModularFormClass MatrixGroups in
open OMA.S_mo_345761 in
theorem OMA.solution : type_of% @OMA.S_mo_345761.main := by
  have proj (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] (k m : ℤ)
      (h : ModularForm Γ m) (x : ⨁ n : ℤ, ModularForm Γ n) :
      ∃ c : ModularForm Γ (k-m), DirectSum.of (ModularForm Γ) k
        ((x * DirectSum.of (ModularForm Γ) m h) k) =
        DirectSum.of (ModularForm Γ) (k-m) c * DirectSum.of (ModularForm Γ) m h := by
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, by simp⟩
    | of i a =>
      by_cases e : k = i + m
      · subst k
        have aux (j : ℤ) (hj : i = j) : ∃ c : ModularForm Γ j,
            DirectSum.of (ModularForm Γ) i a = DirectSum.of (ModularForm Γ) j c := by
          subst j
          exact ⟨a, rfl⟩
        obtain ⟨c, hc⟩ := aux (i+m-m) (by omega)
        exact ⟨c, by rw [← hc, DirectSum.of_mul_of, DirectSum.of_eq_same]⟩
      exact ⟨0, by rw [DirectSum.of_mul_of, DirectSum.of_eq_of_ne _ _ _ e, map_zero,
        map_zero, zero_mul]⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a+b, by rw [add_mul, DirectSum.add_apply, map_add, ha, hb, map_add, add_mul]⟩
  have point (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.HasDetOne] (k m : ℤ)
      (f g : ModularForm Γ k) (h : ModularForm Γ m) :
      CongModForm f g h ↔ ∃ c : ModularForm Γ (k-m), ∀ z : ℍ, (f-g) z = c z * h z := by
    unfold CongModForm
    apply exists_congr
    intro c
    have e : DirectSum.of (ModularForm Γ) (k-m) c * DirectSum.of (ModularForm Γ) m h =
        DirectSum.of (ModularForm Γ) k ((c.mul h).mcast (sub_add_cancel k m)) := by
      rw [DirectSum.of_mul_of]
      exact DirectSum.of_eq_of_gradedMonoid_eq
        (ModularForm.gradedMonoid_eq_of_cast (sub_add_cancel k m) rfl)
    rw [e, (DirectSum.of_injective k).eq_iff]
    refine ⟨fun a z => congrArg (fun u : ModularForm Γ k => u z) a, ?_⟩
    intro he
    apply ModularForm.ext
    exact he
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ _ k m h
    unfold CongModForm
    refine ⟨⟨fun f => ⟨0, by simp⟩, ?_, ?_⟩, ?_, ?_⟩
    · rintro f g ⟨c, hc⟩
      exact ⟨-c, by rw [← neg_sub, map_neg, hc, map_neg, neg_mul]⟩
    · rintro f g l ⟨c, hc⟩ ⟨d, hd⟩
      exact ⟨c+d, by rw [← sub_add_sub_cancel f g l, map_add, hc, hd, map_add, add_mul]⟩
    · rintro f g a b ⟨c, hc⟩ ⟨d, hd⟩
      exact ⟨c+d, by rw [show f+a-(g+b) = (f-g)+(a-b) by abel, map_add, hc, hd, map_add, add_mul]⟩
    · rintro a f g ⟨c, hc⟩
      exact ⟨a • c, by rw [← smul_sub, DirectSum.of_smul, hc, DirectSum.of_smul, smul_mul_assoc]⟩
  · intro Γ _ k m f g h
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, hc⟩
      exact ⟨_, hc.trans (mul_comm _ _)⟩
    rintro ⟨x, hx⟩
    have a := proj Γ k m h x
    rwa [mul_comm x, ← hx, DirectSum.of_eq_same] at a
  · intro Γ _ k l m ne f g h
    rw [Ideal.mem_span_singleton]
    simp only [CongModForm, sub_zero]
    constructor
    · rintro ⟨x, hx⟩
      have a := proj Γ k m h x
      have b := proj Γ l m h (-x)
      rw [mul_comm x, ← hx, DirectSum.sub_apply, DirectSum.of_eq_same,
        DirectSum.of_eq_of_ne _ _ _ ne, sub_zero] at a
      rw [neg_mul, mul_comm x, ← hx, neg_sub, DirectSum.sub_apply, DirectSum.of_eq_same,
        DirectSum.of_eq_of_ne _ _ _ ne.symm, sub_zero] at b
      exact ⟨a,b⟩
    rintro ⟨⟨c,hc⟩,⟨d,hd⟩⟩
    rw [hc, hd, ← sub_mul, mul_comm]
    exact dvd_mul_right _ _
  · intro k m lt f g h
    rw [point]
    constructor
    · rintro ⟨c, hc⟩
      have zc := ModularFormClass.levelOne_neg_weight_eq_zero (sub_neg.mpr lt) c
      apply sub_eq_zero.mp
      exact ModularForm.ext fun z => by rw [hc, zc]; simp
    rintro rfl
    exact ⟨0, by simp⟩
  · intro k f g
    rw [point]
    constructor
    · constructor
      · rintro ⟨c, hc⟩
        refine ⟨CuspForm.ofMulDiscriminant c, ModularForm.ext fun z => ?_⟩
        rw [hc, mul_comm]
        rfl
      rintro ⟨u, hu⟩
      refine ⟨CuspForm.discriminantEquiv u, fun z => ?_⟩
      rw [← hu, mul_comm]
      exact (ModularForm.discriminant_mul_discriminantEquiv_apply u z).symm
    rw [ModularForm.isCuspForm_iff_coeffZero_eq_zero, FunLike.coe_sub,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL, map_sub, sub_eq_zero]
  · simp only [point]
    have sq (z : ℍ) : (ModularForm.E₄.pow 2) z = ModularForm.E₄ z ^ 2 :=
      congrFun (ModularForm.coe_pow ModularForm.E₄ 2) z
    refine ⟨⟨(1728 : ℂ) • (1 : ModularForm 𝒮ℒ 0), ?_⟩,
      ⟨ModularForm.E₄.pow 2, ?_⟩, ⟨-ModularForm.E₆, ?_⟩⟩ <;>
      intro z <;>
      simp only [FunLike.coe_sub, Pi.sub_apply, ModularForm.coe_mcast, ModularForm.coe_pow,
        Pi.pow_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, FunLike.coe_neg,
        Pi.neg_apply] <;>
      simp [sq, CuspForm.coe_discriminant, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq] <;> ring
  · intro Γ _ k m f h
    rw [Ideal.mem_span_singleton]
    exact ⟨DirectSum.of (ModularForm Γ) k f, by ring⟩
