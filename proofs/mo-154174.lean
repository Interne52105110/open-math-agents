import OMAStatements.S_mo_154174
import Mathlib

/-!
Simplicity gives a faithful conjugation map. Restrict the outer projection to the
centralizer and identify its kernel, then use a section to write normal forms.
-/

open OMA.S_mo_154174 in
theorem OMA.solution : type_of% @OMA.S_mo_154174.main := by
  intro S _ _ _ hn σ
  have hc : Subgroup.center S = ⊥ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal _ inferInstance).resolve_right
      (fun h => hn (Subgroup.center_eq_top_iff.mp h))
  have inj : Function.Injective (MulAut.conj (G := S)) := by
    intro x y he
    have e : x * y⁻¹ ∈ Subgroup.center S := by
      rw [Subgroup.mem_center_iff]
      intro z
      have h : MulAut.conj (x * y⁻¹) = 1 := by rw [map_mul,map_inv,he,mul_inv_cancel]
      have k := DFunLike.congr_fun h z
      rw [MulAut.conj_apply] at k
      exact (mul_inv_eq_iff_eq_mul.mp k).symm
    rwa [hc,Subgroup.mem_bot,mul_inv_eq_one] at e
  have nat (τ : MulAut S) (x : S) :
      τ * MulAut.conj x * τ⁻¹ = MulAut.conj (τ x) := by
    ext z
    simp [MulAut.mul_apply,MulAut.conj_apply]
  let C := Subgroup.centralizer ({σ} : Set (MulAut S))
  let p := (outerMap S).comp C.subtype
  have ker (τ : MulAut S) : outerMap S τ = 1 ↔ ∃ x, MulAut.conj x = τ :=
    QuotientGroup.eq_one_iff _
  have mem (τ : MulAut S) : τ ∈ C ↔ τ * σ * τ⁻¹ = σ := by
    rw [mul_inv_eq_iff_eq_mul]
    exact Subgroup.mem_centralizer_singleton_iff
  have fix (x : S) : MulAut.conj x ∈ C ↔ x ∈ fixed σ := by
    rw [Subgroup.mem_centralizer_singleton_iff,eq_comm,← mul_inv_eq_iff_eq_mul,nat,inj.eq_iff]
    rfl
  have char (τ : MulAut S) : outerMap S τ ∈ p.range ↔
      ∃ s : S, τ * σ * τ⁻¹ = MulAut.conj s * σ * (MulAut.conj s)⁻¹ := by
    constructor
    · rintro ⟨u,hu⟩
      change outerMap S u.val = outerMap S τ at hu
      obtain ⟨x,hx⟩ := (ker (τ * u.val⁻¹)).mp (by rw [map_mul,map_inv,hu,mul_inv_cancel])
      refine ⟨x,?_⟩
      have e := (mem _).mp u.property
      rw [hx,mul_inv_rev,inv_inv]
      calc
        _ = τ * u.val⁻¹ * (u.val * σ * u.val⁻¹) * (u.val * τ⁻¹) := by group
        _ = _ := by rw [e]
    · rintro ⟨x,hx⟩
      have hm : (MulAut.conj x)⁻¹ * τ ∈ C := by
        rw [mem,mul_inv_rev,inv_inv]
        calc
          _ = (MulAut.conj x)⁻¹ * (τ * σ * τ⁻¹) * MulAut.conj x := by group
          _ = _ := by rw [hx]; group
      refine ⟨⟨_,hm⟩,?_⟩
      change outerMap S ((MulAut.conj x)⁻¹ * τ) = _
      rw [map_mul,map_inv,(ker _).mpr ⟨x,rfl⟩,inv_one,one_mul]
  refine ⟨p.range,char,?_,?_⟩
  · intro a ha τ
    rw [char,ha,nat,isConj_iff]
    apply exists_congr
    intro s
    rw [← map_inv,← map_mul,← map_mul,inj.eq_iff,eq_comm]
  let i : fixed σ →* C := (MulAut.conj.comp (fixed σ).subtype).codRestrict C
    (fun x => (fix x.val).mpr x.property)
  have exactness : i.range = p.rangeRestrict.ker := by
    ext u
    rw [MonoidHom.mem_ker,Subtype.ext_iff]
    change (∃ x, i x = u) ↔ outerMap S u.val = 1
    rw [ker]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x.val,rfl⟩
    · rintro ⟨x,hx⟩
      exact ⟨⟨x,(fix x).mp (hx.symm ▸ u.property)⟩,Subtype.ext hx⟩
  let E : GroupExtension (fixed σ) C p.range :=
    ⟨i,p.rangeRestrict,fun _ _ h => Subtype.ext (inj (congrArg Subtype.val h)),
      exactness,p.rangeRestrict_surjective⟩
  refine ⟨E,fun _ => rfl,fun _ => rfl,?_⟩
  intro t
  have sec (h : p.range) : E.rightHom (t h) = h := t.rightInverse_rightHom h
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro ⟨x,h⟩ ⟨y,k⟩ e
    change E.inl x * t h = E.inl y * t k at e
    have a := congrArg E.rightHom e
    rw [map_mul,map_mul,E.rightHom_inl,E.rightHom_inl,one_mul,one_mul,sec,sec] at a
    subst k
    rw [E.inl_injective (mul_right_cancel e)]
  · intro u
    have hu : u * (t (E.rightHom u))⁻¹ ∈ E.inl.range := by
      rw [E.range_inl_eq_ker_rightHom,MonoidHom.mem_ker,map_mul,map_inv,sec,mul_inv_cancel]
    obtain ⟨x,hx⟩ := hu
    exact ⟨(x,E.rightHom u),by change E.inl x * _ = _; rw [hx,inv_mul_cancel_right]⟩
  · intro h y
    apply inj
    rw [← nat]
    exact congrArg Subtype.val (E.inl_conjAct_comm (e := t h) (n := y))
  · intro h k
    have hu : t h * t k * (t (h*k))⁻¹ ∈ E.inl.range := by
      rw [E.range_inl_eq_ker_rightHom,MonoidHom.mem_ker,map_mul,map_mul,map_inv,sec,sec,sec,
        mul_inv_cancel]
    obtain ⟨z,hz⟩ := hu
    refine ⟨z,hz,?_⟩
    intro x y
    rw [map_mul,map_mul,E.inl_conjAct_comm,hz]
    group
