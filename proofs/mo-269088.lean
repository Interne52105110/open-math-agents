import OMAStatements.S_mo_269088
import Mathlib

/-!
Use naturality to descend the bootstrap isomorphism along a free resolution
in the first variable when the second has free K groups. Resolve the second
variable next. The connecting homomorphism, transported across the first
isomorphism, maps onto the indicated kernel. Flat quotients make it zero.
-/

open OMA.S_mo_269088 in
theorem OMA.solution : type_of% @OMA.S_mo_269088.main := by
  intro S
  let _ := S.kGroup
  have inj {C F B : S.Alg} {v : S.Hom C F} {u : S.Hom F B}
      (h : S.IsExactSeq v u) (hu : ∀ i, Function.Surjective (S.KMap u i)) (i : ZMod 2) :
      Function.Injective (S.KMap v i) := by
    obtain ⟨d,hd⟩ := S.sixTermExact h
    suffices ∀ j, Function.Injective (S.KMap v (j+1)) by
      have hi := this (i-1)
      rw [sub_add_cancel] at hi
      exact hi
    intro j
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := ((hd j).2.2 x).mp hx
    exact ((hd j).2.1 y).mpr (hu j y)
  have iso {A D : S.Alg} (B : S.Alg) (f : S.Hom A D)
      (hf : ∀ i, Function.Bijective (S.KMap f i)) (i : ZMod 2) :
      Function.Bijective (gradedTensorMap (H' := S.K B) (H'' := S.K B)
        (S.KMap f) (fun _ => LinearMap.id) i) := by
    let e := fun j => LinearEquiv.ofBijective (S.KMap f j) (hf j)
    exact ((TensorProduct.congr (e 0) (LinearEquiv.refl ℤ (S.K B i))).prodCongr
      (TensorProduct.congr (e 1) (LinearEquiv.refl ℤ (S.K B (i+1))))).bijective
  have free (h : Hypothesis1 S) (A B : S.Alg) (ha : S.IsNuclear A)
      (hb : ∀ i, Module.Free ℤ (S.K B i)) (i : ZMod 2) :
      Function.Bijective (S.alpha A B i) := by
    obtain ⟨C,F,v,u,he,hf,hc,_,fc,hu⟩ := S.free_resolution A
    obtain ⟨D,g,hd,hg⟩ := S.bootstrap_iso_of_free C fc
    have ac (j : ZMod 2) : Function.Bijective (S.alpha C B j) := by
      apply (Function.Bijective.of_comp_iff _ (iso B g hg j)).mp
      change Function.Bijective (LinearMap.comp (S.alpha C B j) _)
      rw [← S.alpha_natural_left]
      exact (h D C B g (S.nuclear_of_bootstrap hd) (hc ha) hb hg j).comp
        (S.alpha_bijective_of_bootstrap B hd j)
    have af := S.alpha_bijective_of_bootstrap B hf
    obtain ⟨_,hk⟩ := S.sixTermExact he
    obtain ⟨d,hd'⟩ := S.sixTermExact (S.exact_rTensor B ha he)
    let T := fun {X Y : S.Alg} (f : S.Hom X Y) (j : ZMod 2) =>
      gradedTensorMap (H' := S.K B) (H'' := S.K B) (S.KMap f) (fun _ => LinearMap.id) j
    have nv (j : ZMod 2) (x : GradedTensor (S.K C) (S.K B) j) :
        S.KMap (S.rTensor v B) j (S.alpha C B j x) = S.alpha F B j (T v j x) :=
      LinearMap.congr_fun (S.alpha_natural_left v B j) x
    have nu (x : GradedTensor (S.K F) (S.K B) i) :
        S.KMap (S.rTensor u B) i (S.alpha F B i x) = S.alpha A B i (T u i x) :=
      LinearMap.congr_fun (S.alpha_natural_left u B i) x
    have ti (j : ZMod 2) : Function.Injective (T v j) :=
      Function.Injective.prodMap
        (Module.Flat.rTensor_preserves_injective_linearMap (M := S.K B j) _ (inj he hu 0))
        (Module.Flat.rTensor_preserves_injective_linearMap (M := S.K B (j+1)) _ (inj he hu 1))
    have sur : Function.Surjective (S.KMap (S.rTensor u B) i) := by
      intro y
      apply ((hd' i).2.1 y).mp
      obtain ⟨x,hx⟩ := (ac (i+1)).2 (d i y)
      have hz := ((hd' i).2.2 _).mpr ⟨y,rfl⟩
      rw [← hx,nv] at hz
      have ex := (af (i+1)).1 (hz.trans (map_zero _).symm)
      have e := ti (i+1) (ex.trans (map_zero _).symm)
      rw [← hx,e,map_zero]
    have ts : Function.Surjective (T u i) :=
      Function.Surjective.prodMap (LinearMap.rTensor_surjective (S.K B i) (hu 0))
        (LinearMap.rTensor_surjective (S.K B (i+1)) (hu 1))
    constructor
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨y,rfl⟩ := ts x
      rw [← nu] at hx
      obtain ⟨z,hz⟩ := ((hd' i).1 _).mp hx
      obtain ⟨w,rfl⟩ := (ac i).2 z
      rw [nv] at hz
      rw [← (af i).1 hz]
      exact Prod.ext (((rTensor_exact (S.K B i) (hk 0).1 (hu 0)) _).mpr ⟨w.1,rfl⟩)
        (((rTensor_exact (S.K B (i+1)) (hk 1).1 (hu 1)) _).mpr ⟨w.2,rfl⟩)
    · intro x
      obtain ⟨y,rfl⟩ := sur x
      obtain ⟨w,rfl⟩ := (af i).2 y
      exact ⟨T u i w,(nu w).symm⟩
  have full (h : Hypothesis1 S) : KunnethExactSeq S := by
    intro A B C F v u ha he ff fc hu
    have ac := free h A C ha fc
    have af := free h A F ha ff
    obtain ⟨_,hk⟩ := S.sixTermExact he
    obtain ⟨d,hd⟩ := S.sixTermExact (S.exact_lTensor ha he)
    let T := fun {X Y : S.Alg} (f : S.Hom X Y) (j : ZMod 2) =>
      gradedTensorMap (G' := S.K A) (G'' := S.K A) (fun _ => LinearMap.id) (S.KMap f) j
    have nv (j : ZMod 2) (x : GradedTensor (S.K A) (S.K C) j) :
        S.KMap (S.lTensor A v) j (S.alpha A C j x) = S.alpha A F j (T v j x) :=
      LinearMap.congr_fun (S.alpha_natural_right A v j) x
    have nu (i : ZMod 2) (x : GradedTensor (S.K A) (S.K F) i) :
        S.KMap (S.lTensor A u) i (S.alpha A F i x) = S.alpha A B i (T u i x) :=
      LinearMap.congr_fun (S.alpha_natural_right A u i) x
    let e := fun i => LinearEquiv.ofBijective (S.alpha A C i) (ac i)
    let b := fun i => (e (i+1)).symm.toLinearMap.comp (d i)
    have be (i : ZMod 2) (x : S.K (S.tensor A B) i) :
        S.alpha A C (i+1) (b i x) = d i x := (e (i+1)).apply_symm_apply _
    have mem (i : ZMod 2) (x : S.K (S.tensor A B) i) : b i x ∈ LinearMap.ker (T v (i+1)) := by
      rw [LinearMap.mem_ker]
      apply (af _).1
      rw [map_zero,← nv,be]
      exact ((hd i).2.2 _).mpr ⟨x,rfl⟩
    refine ⟨fun i => (b i).codRestrict _ (mem i), ?_⟩
    intro i
    have ts : Function.Surjective (T u i) :=
      Function.Surjective.prodMap (LinearMap.lTensor_surjective (S.K A 0) (hu i))
        (LinearMap.lTensor_surjective (S.K A 1) (hu (i+1)))
    refine ⟨?_,?_,?_⟩
    · apply (injective_iff_map_eq_zero _).mpr
      intro x hx
      obtain ⟨y,rfl⟩ := ts x
      rw [← nu] at hx
      obtain ⟨z,hz⟩ := ((hd i).1 _).mp hx
      obtain ⟨w,rfl⟩ := (ac i).2 z
      rw [nv] at hz
      rw [← (af i).1 hz]
      exact Prod.ext (((lTensor_exact (S.K A 0) (hk i).1 (hu i)) _).mpr ⟨w.1,rfl⟩)
        (((lTensor_exact (S.K A 1) (hk (i+1)).1 (hu (i+1))) _).mpr ⟨w.2,rfl⟩)
    · intro x
      constructor
      · intro hx
        have hz : b i x = 0 := congrArg Subtype.val hx
        have hd0 := (be i x).symm.trans ((congrArg (S.alpha A C _) hz).trans (map_zero _))
        obtain ⟨y,rfl⟩ := ((hd i).2.1 x).mp hd0
        obtain ⟨w,rfl⟩ := (af i).2 y
        exact ⟨T u i w,(nu i w).symm⟩
      · rintro ⟨y,rfl⟩
        obtain ⟨w,rfl⟩ := ts y
        apply Subtype.ext
        change b i _ = 0
        apply (ac _).1
        rw [be,map_zero,← nu]
        exact ((hd i).2.1 _).mpr ⟨_,rfl⟩
    · intro x
      have hz : T v (i+1) x.val = 0 := x.property
      have hx := (nv (i+1) x.val).trans ((congrArg (S.alpha A F _) hz).trans (map_zero _))
      obtain ⟨y,hy⟩ := ((hd i).2.2 _).mp hx
      exact ⟨y,Subtype.ext ((ac _).1 ((be i y).trans hy))⟩
  refine ⟨⟨?_,?_⟩,full⟩
  · intro h A B ha hb i
    obtain ⟨C,F,v,u,he,_,_,ff,fc,hu⟩ := S.free_resolution B
    obtain ⟨β,hβ⟩ := full h A B C F v u ha he ff fc hu
    obtain ⟨_,hk⟩ := S.sixTermExact he
    have ti (j : ZMod 2) : Function.Injective (gradedTensorMap (G' := S.K A) (G'' := S.K A)
        (fun _ => LinearMap.id) (S.KMap v) j) :=
      Function.Injective.prodMap
        (LinearMap.lTensor_injective_of_exact_of_flat _ (hu j) _ (inj he hu j) (hk j).1 (S.K A 0))
        (LinearMap.lTensor_injective_of_exact_of_flat _ (hu (j+1)) _ (inj he hu (j+1))
          (hk (j+1)).1 (S.K A 1))
    refine ⟨(hβ i).1,fun x => ((hβ i).2.1 x).mp ?_⟩
    exact Subtype.ext (ti (i+1) ((β i x).property.trans (map_zero _).symm))
  · intro h A D B f ha hd hb hf i
    have tb (j : ZMod 2) : Module.IsTorsionFree ℤ (S.K B j) := by infer_instance
    apply (Function.Bijective.of_comp_iff _ (h A B ha tb i)).mp
    change Function.Bijective (LinearMap.comp _ (S.alpha A B i))
    rw [S.alpha_natural_left]
    exact (h D B hd tb i).comp (iso B f hf i)
