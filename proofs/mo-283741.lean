import OMAStatements.S_mo_283741
import Mathlib

/-!
Reduce the integral modulo one and descend through the kernel. Divisibility
extends the character to all chains. Projectivity lifts it to the reals,
and the integral difference defines the integer correction.
-/

open OMA.S_mo_283741 in
theorem OMA.solution : type_of% @OMA.S_mo_283741.main := by
  intro ι C3 C4 _ _ Z b u I bu iu ker
  let π : ℝ →+ T := QuotientAddGroup.mk' _
  let f := π.comp I
  have hf : b.ker ≤ f.ker := by
    intro x hx
    change (I x : T) = 0
    obtain ⟨n,hn⟩ := ker x hx
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨n,by simpa using hn⟩
  let j := Z.subtype.comp (QuotientAddGroup.kerLift b)
  have ji : Function.Injective j :=
    Subtype.val_injective.comp (QuotientAddGroup.kerLift_injective b)
  obtain ⟨H,hH⟩ := (Module.Baer.of_divisible T).extension_property_addMonoidHom j ji
    (QuotientAddGroup.lift b.ker f hf)
  let h := H.comp Z.subtype
  have hb (x : C3) : h (b x) = (I x : T) :=
    DFunLike.congr_fun hH (QuotientAddGroup.mk' b.ker x)
  have sur : Function.Surjective π := QuotientAddGroup.mk'_surjective _
  obtain ⟨R,hR⟩ := Module.projective_lifting_property π.toIntLinearMap H.toIntLinearMap sur
  let r := R.toAddMonoidHom
  have hr (z : Z) : h z = (r z.val : T) := (DFunLike.congr_fun hR z.val).symm
  have dif (x : C3) : ∃ n : ℤ, (n : ℝ) = I x - r (b x).val := by
    have e : ((I x - r (b x).val : ℝ) : T) = 0 := by
      rw [AddCircle.coe_sub, ← hr, hb, sub_self]
    obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp e
    exact ⟨n,by simpa using hn⟩
  choose w hw using dif
  let W : C3 →+ ℤ := {
    toFun := w
    map_zero' := by exact_mod_cast (show (w 0 : ℝ) = 0 by simp [hw])
    map_add' := by
      intro x y
      apply Int.cast_injective (α := ℝ)
      rw [Int.cast_add,hw,hw,hw,map_add,map_add,AddSubgroup.coe_add,map_add]
      ring }
  have hw' (x : C3) : (W x : ℝ) = I x - r (b x).val := hw x
  refine ⟨h,r,W,hb,hr,fun x => ?_,?_,?_,?_⟩
  · rw [hw',sub_add_cancel]
  · intro y
    apply Int.cast_injective (α := ℝ)
    simp [hw',bu,iu]
  · intro x hx
    simp [hw',hx]
  · intro k
    constructor
    · intro hk
      have sub : b.range ≤ (k-h).ker := by
        rintro _ ⟨x,rfl⟩
        change k (b x) - h (b x) = 0
        rw [hk,hb,sub_self]
      refine ⟨QuotientAddGroup.lift _ _ sub, ?_, ?_⟩
      · intro z
        change k z = h z + (k z - h z)
        abel
      · intro a ha
        apply AddMonoidHom.ext
        intro q
        obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective b.range q
        change a (QuotientAddGroup.mk' b.range z) = k z - h z
        rw [ha z]
        abel
    · rintro ⟨a,ha,_⟩ x
      have e : QuotientAddGroup.mk' b.range (b x) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).mpr ⟨x,rfl⟩
      rw [ha,e,map_zero,add_zero,hb]

