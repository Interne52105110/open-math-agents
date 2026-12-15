import OMAStatements.S_mo_342181
import Mathlib

/-!
Finite paths in the Cayley graph both separate elements by finite actions and
give finite cores in quotient graphs. A core gives a retract. A nonabelian
retract of a rank two free group is the whole group by Hopficity.
Factor along the finite interval of overgroups, and use determinants on
abelianization to rule out finite generation.
-/

open OMA.S_mo_342181 in
theorem OMA.solution : type_of% @OMA.S_mo_342181.main := by
  classical
  let a : Fin 2 → F := FreeGroup.of
  let Good (P : Set F) := ∀ (X : Type) (φ : F →* Equiv.Perm X) (v : F → X),
    (∀ i x, x ∈ P → a i * x ∈ P → φ (a i) (v x) = v (a i * x)) →
    ∀ x ∈ P, φ x (v 1) = v x
  have extend (g : F) : ∀ (P : Set F), P.Finite → Good P → ∀ y ∈ P,
      ∃ Q : Set F, Q.Finite ∧ Good Q ∧ P ⊆ Q ∧ g * y ∈ Q := by
    induction g using FreeGroup.induction_on with
    | C1 => exact fun P h k y hy => ⟨P,h,k,Set.Subset.rfl,by rwa [one_mul]⟩
    | of i =>
      intro P h k y hy
      refine ⟨_, h.insert (a i * y), ?_, Set.subset_insert _ _, Set.mem_insert _ _⟩
      intro X φ v hv
      have H := k X φ v (fun j x u w => hv j x (Set.mem_insert_of_mem _ u)
        (Set.mem_insert_of_mem _ w))
      rintro x (rfl | hx)
      · rw [map_mul, Equiv.Perm.mul_apply, H y hy]
        exact hv i y (Set.mem_insert_of_mem _ hy) (Set.mem_insert _ _)
      exact H x hx
    | inv_of i _ =>
      intro P h k y hy
      refine ⟨_, h.insert ((a i)⁻¹ * y), ?_, Set.subset_insert _ _, Set.mem_insert _ _⟩
      intro X φ v hv
      have H := k X φ v (fun j x u w => hv j x (Set.mem_insert_of_mem _ u)
        (Set.mem_insert_of_mem _ w))
      rintro x (rfl | hx)
      · rw [map_mul, Equiv.Perm.mul_apply, H y hy, map_inv]
        apply (φ (a i)).injective
        rw [show ∀ (X : Type) (e : Equiv.Perm X) (x : X), e (e⁻¹ x) = x from fun _ e x => e.apply_symm_apply x]
        symm
        simpa using hv i ((a i)⁻¹ * y) (Set.mem_insert _ _)
          (by rw [mul_inv_cancel_left]; exact Set.mem_insert_of_mem _ hy)
      exact H x hx
    | mul x y hx hy =>
      intro P h k z hz
      obtain ⟨Q,u,v,w,t⟩ := hy P h k z hz
      obtain ⟨R,b,c,d,e⟩ := hx Q u v _ t
      exact ⟨R,b,c,w.trans d,by rwa [mul_assoc]⟩
  have paths (x y : F) : ∃ P : Set F, P.Finite ∧ Good P ∧ 1 ∈ P ∧ x ∈ P ∧ y ∈ P := by
    obtain ⟨Q,u,v,w,t⟩ := extend x {1} (Set.finite_singleton _)
      (by intro X φ z _ b hb; simp only [Set.mem_singleton_iff] at hb; simp [hb]) 1 rfl
    obtain ⟨R,b,c,d,e⟩ := extend y Q u v 1 (w rfl)
    rw [mul_one] at t e
    exact ⟨R,b,c,d (w rfl),d t,e⟩
  have hopf (f : F →* F) (hf : Function.Surjective f) : Function.Injective f := by
    intro x y he
    obtain ⟨P,hP,hG,h1,hx,hy⟩ := paths x y
    let _ : Finite P := hP
    let v : F → P := fun z => if h : z ∈ P then ⟨z,h⟩ else ⟨1,h1⟩
    have hv (z) (hz : z ∈ P) : (v z).val = z := by simp [v,hz]
    have step (i : Fin 2) : ∃ σ : Equiv.Perm P, ∀ z ∈ P, a i * z ∈ P →
        σ (v z) = v (a i * z) := by
      let S := {z : P // a i * z.val ∈ P}
      obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair
        (fun z : S => z.val) (fun z : S => (⟨a i * z.val.val,z.property⟩ : P))
        Subtype.val_injective (fun _ _ h => Subtype.ext (Subtype.ext
          (mul_left_cancel (congrArg Subtype.val h))))
      refine ⟨σ, fun z hz hu => ?_⟩
      simpa [v,hz,hu] using hσ ⟨⟨z,hz⟩,hu⟩
    choose σ hσ using step
    let φ := FreeGroup.lift σ
    have h := hG P φ v (by intro i z hz hu; simpa [φ,a] using hσ i z hz hu)
    let T := fun ψ : F →* Equiv.Perm P => ψ.comp f
    have ht : Function.Injective T := fun _ _ e => MonoidHom.ext
      (fun z => by obtain ⟨w,rfl⟩ := hf z; exact DFunLike.congr_fun e w)
    let _ : Finite (F →* Equiv.Perm P) := Finite.of_equiv
      (Fin 2 → Equiv.Perm P) FreeGroup.lift
    obtain ⟨ψ,hψ⟩ := Finite.surjective_of_injective ht φ
    have eq : φ x = φ y := by rw [← hψ]; exact congrArg ψ he
    have hxy := h x hx
    rw [eq,h y hy] at hxy
    exact (hv x hx).symm.trans ((congrArg Subtype.val hxy.symm).trans (hv y hy))
  have onto (L : Subgroup F) (hn : ∃ x y : L, x * y ≠ y * x) :
      ∃ p : L →* F, Function.Surjective p := by
    let I := IsFreeGroup.Generators L
    let e : L ≃* FreeGroup I := IsFreeGroup.toFreeGroup L
    have hi : Nontrivial I := by
      by_contra! h
      obtain ⟨x,y,hxy⟩ := hn
      have comm (u v : FreeGroup I) : u * v = v * u := by
        cases isEmpty_or_nonempty I with
        | inl hem =>
          have he (z : FreeGroup I) : z = 1 := by
            induction z using FreeGroup.induction_on with
            | C1 => rfl
            | of i => exact isEmptyElim i
            | inv_of i _ => exact isEmptyElim i
            | mul _ _ h₁ h₂ => simp [h₁,h₂]
          rw [he u,one_mul,mul_one]
        | inr hne =>
          let _ : Unique I := uniqueOfSubsingleton hne.some
          exact (FreeGroup.mulEquivIntOfUnique (α := I)).injective
            (by rw [map_mul,map_mul,mul_comm])
      exact hxy (e.injective (by rw [map_mul,map_mul,comm]))
    obtain ⟨i,j,hij⟩ := exists_pair_ne I
    let b : I → Fin 2 := fun t => if t = i then 0 else 1
    have hb : Function.Surjective b := by
      intro t
      fin_cases t
      · exact ⟨i,by simp [b]⟩
      · exact ⟨j,by simp [b,hij.symm]⟩
    exact ⟨(FreeGroup.map b).comp e.toMonoidHom,
      (FreeGroup.map_surjective hb).comp e.surjective⟩
  have rigid (g : F →* F) (hn : ∃ x y : F, g x * g y ≠ g y * g x) :
      Function.Injective g := by
    obtain ⟨x,y,h⟩ := hn
    obtain ⟨p,hp⟩ := onto g.range ⟨g.rangeRestrict x,g.rangeRestrict y,
      fun e => h (congrArg Subtype.val e)⟩
    have H := hopf (p.comp g.rangeRestrict) (hp.comp g.rangeRestrict_surjective)
    exact fun _ _ e => H (congrArg p (Subtype.ext e))
  have nc : a 0 * a 1 ≠ a 1 * a 0 := by
    intro e
    have h := congrArg FreeGroup.toWord e
    change [((0 : Fin 2),true),(1,true)] = [(1,true),(0,true)] at h
    contradiction
  have fin (f : Monoid.End F) (hf : Function.Injective f) :
      (overgroups f.range).Finite := by
    obtain ⟨P,hP,hG,h1,h0,h2⟩ := paths (f (a 0)) (f (a 1))
    let D := Set.image2 (fun x y : F => x⁻¹ * y) P P
    have hd : D.Finite := hP.image2 _ hP
    apply (hd.powerset.image Subgroup.closure).subset
    rintro K ⟨hk,⟨e⟩⟩
    let L := Subgroup.closure (D ∩ (K : Set F))
    refine ⟨D ∩ (K : Set F),Set.inter_subset_left,?_⟩
    have lk : L ≤ K := (Subgroup.closure_le _).mpr Set.inter_subset_right
    let q : F → F ⧸ K := QuotientGroup.mk
    have qm (x y : F) : q (x * y) = x • q y := rfl
    have qk (x : K) : q x = q 1 := (QuotientGroup.eq.mpr
      (by simp : (1 : F)⁻¹ * x.val ∈ K)).symm
    have rep (u : F ⧸ K) : ∃ r : F, (u = q 1 → r = 1) ∧
        (u ∈ q '' P → r ∈ P ∧ q r = u) := by
      by_cases h : u = q 1
      · exact ⟨1,fun _ => rfl,fun _ => ⟨h1,h.symm⟩⟩
      by_cases b : u ∈ q '' P
      · obtain ⟨r,hr,hu⟩ := b
        exact ⟨r,fun z => (h z).elim,fun _ => ⟨hr,hu⟩⟩
      exact ⟨1,fun _ => rfl,fun z => (b z).elim⟩
    choose r hr using rep
    let d (x : F) := (r (q x))⁻¹ * x
    have dk (x : K) : d x = x.val := by
      unfold d
      rw [(hr _).1 (qk x),inv_one,one_mul]
    have dp (x) (hx : x ∈ P) : d x ∈ L := by
      obtain ⟨u,v⟩ := (hr (q x)).2 ⟨x,hx,rfl⟩
      exact Subgroup.subset_closure ⟨⟨_,u,x,hx,rfl⟩,QuotientGroup.eq.mp v⟩
    let w (i : Fin 2) (u : F ⧸ K) :=
      if ∃ x ∈ P, q x = u ∧ a i * x ∈ P then
        (r (a i • u))⁻¹ * a i * r u else (1 : F)
    have we (i x) (hx : x ∈ P) (hy : a i * x ∈ P) :
        w i (q x) * d x = d (a i * x) := by
      simp only [w, if_pos (show ∃ z ∈ P, q z = q x ∧ a i * z ∈ P from ⟨x,hx,rfl,hy⟩),d,qm]
      group
    have wl (i u) : w i u ∈ L := by
      by_cases h : ∃ x ∈ P, q x = u ∧ a i * x ∈ P
      · obtain ⟨x,hx,rfl,hy⟩ := h
        rw [← mul_inv_cancel_right (w i (q x)) (d x),we i x hx hy]
        exact L.mul_mem (dp _ hy) (L.inv_mem (dp _ hx))
      simp [w,h]
    let X := (F ⧸ K) × F
    let σ (i : Fin 2) : Equiv.Perm X :=
      { toFun := fun z => (a i • z.1, w i z.1 * z.2)
        invFun := fun z => ((a i)⁻¹ • z.1,(w i ((a i)⁻¹ • z.1))⁻¹ * z.2)
        left_inv := by intro z; simp
        right_inv := by intro z; simp }
    let φ := FreeGroup.lift σ
    have act (g : F) (u : F ⧸ K) : ∃ b ∈ L, ∀ t : F, φ g (u,t) = (g • u,b*t) := by
      induction g using FreeGroup.induction_on generalizing u with
      | C1 => exact ⟨1,L.one_mem,fun t => by simp⟩
      | of i =>
        refine ⟨_,wl i u,fun t => ?_⟩
        rw [show φ (FreeGroup.of i) = σ i from FreeGroup.lift_apply_of]
        rfl
      | inv_of i ih =>
        obtain ⟨b,hb,H⟩ := ih ((a i)⁻¹ • u)
        refine ⟨b⁻¹,L.inv_mem hb,fun t => ?_⟩
        rw [map_inv]
        apply (φ (a i)).injective
        rw [show ∀ (X : Type) (e : Equiv.Perm X) (x : X), e (e⁻¹ x) = x from fun _ e x => e.apply_symm_apply x,H,smul_inv_smul,mul_inv_cancel_left]
      | mul x y hx hy =>
        obtain ⟨c,hc,C⟩ := hy u
        obtain ⟨b,hb,B⟩ := hx (y • u)
        exact ⟨_,L.mul_mem hb hc,fun t => by
          rw [map_mul,Equiv.Perm.mul_apply,C,B,mul_smul,mul_assoc]⟩
    let v (x : F) : X := (q x,d x)
    have H := hG X φ v (by
      intro i x hx hy
      rw [show φ (a i) = σ i from FreeGroup.lift_apply_of]
      exact Prod.ext (qm _ _).symm (we i x hx hy))
    let b (x : K) := (φ x.val (q 1,1)).2
    have B (x : K) (t : F) : φ x.val (q 1,t) = (q 1,b x * t) := by
      obtain ⟨c,_,hc⟩ := act x (q 1)
      have hs : x.val • q 1 = q 1 := by rw [← qm,mul_one,qk]
      simp only [b,hc,hs,mul_one]
    have bl (x : K) : b x ∈ L := by
      obtain ⟨c,hc,Hc⟩ := act x (q 1)
      unfold b
      rw [Hc,mul_one]
      exact hc
    let p : K →* F :=
      { toFun := b
        map_one' := by simp [b]
        map_mul' := by
          intro x y
          change (φ (x.val * y.val) (q 1,1)).2 = b x * b y
          rw [map_mul,Equiv.Perm.mul_apply,B,B,mul_one] }
    have fix (x : K) (hx : x.val ∈ L) : p x = x.val := by
      have aux (z : F) (hz : z ∈ L) : ∀ h : z ∈ K, p ⟨z,h⟩ = z := by
        induction hz using Subgroup.closure_induction with
        | mem z hz =>
          rintro h
          obtain ⟨⟨s,hs,t,ht,rfl⟩,_⟩ := hz
          have eq := QuotientGroup.eq.mpr h
          have hh := H t ht
          have ev : φ s (v (s⁻¹ * t)) = v t := by
            obtain ⟨c,_,hc⟩ := act s (q 1)
            have hq := qk ⟨s⁻¹*t,h⟩
            have hd' := dk ⟨s⁻¹*t,h⟩
            have hS := H s hs
            have d1 : d 1 = 1 := dk 1
            simp only [v,d1,hc,mul_one] at hS
            have ce : c = d s := congrArg Prod.snd hS
            change q (s⁻¹*t) = q 1 at hq
            change d (s⁻¹*t) = s⁻¹*t at hd'
            change q s = q t at eq
            simp only [v,hq,hd',hc,ce]
            apply Prod.ext
            · change s • q 1 = q t
              rw [← qm,mul_one,eq]
            change d s * (s⁻¹ * t) = d t
            unfold d
            rw [eq]
            group
          have E : φ (s⁻¹*t) (v 1) = v (s⁻¹*t) := by
            apply (φ s).injective
            rw [← Equiv.Perm.mul_apply,← map_mul,mul_inv_cancel_left,hh,ev]
          have d1 : d 1 = 1 := dk 1
          have ed := congrArg Prod.snd E
          change (φ (s⁻¹*t) (q 1,d 1)).2 = d (s⁻¹*t) at ed
          rw [d1] at ed
          exact ed.trans (dk ⟨_,h⟩)
        | one => exact fun _ => map_one p
        | mul x y hx hy ix iy =>
          intro _
          exact (map_mul p ⟨x,lk hx⟩ ⟨y,lk hy⟩).trans (congrArg₂ (· * ·) (ix _) (iy _))
        | inv x hx ih =>
          intro _
          exact (map_inv p ⟨x,lk hx⟩).trans (congrArg Inv.inv (ih _))
      exact aux x hx x.property
    have small (i : Fin 2) : f (a i) ∈ L := by
      have hi : f (a i) ∈ P := by fin_cases i <;> assumption
      have he : d (f (a i)) = f (a i) := dk ⟨_,hk (show f (a i) ∈ f.range from ⟨_,rfl⟩)⟩
      rw [← he]
      exact dp _ hi
    let z (i : Fin 2) : K := ⟨_,lk (small i)⟩
    have hi : Function.Injective (p.comp e.symm.toMonoidHom) := by
      apply rigid
      refine ⟨e (z 0),e (z 1),?_⟩
      simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]
      rw [fix (z 0) (small 0),fix (z 1) (small 1)]
      change f (a 0) * f (a 1) ≠ f (a 1) * f (a 0)
      rw [← map_mul,← map_mul]
      exact hf.ne nc
    apply le_antisymm lk
    intro x hx
    let y : K := ⟨x,hx⟩
    let t : K := ⟨b y,lk (bl y)⟩
    have et : e t = e y := hi (by
      simp only [MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,MulEquiv.symm_apply_apply]
      exact fix t (bl y))
    have ey : b y = x := congrArg Subtype.val (e.injective et)
    rw [← ey]
    exact bl y
  refine ⟨fin,?_,?_⟩
  · intro f
    constructor
    · intro h
      induction h using Submonoid.closure_induction with
      | mem _ h => exact h.1
      | one => exact Function.injective_id
      | mul _ _ _ _ h k => exact h.comp k
    intro hf
    suffices ∀ n : ℕ, ∀ u : Monoid.End F, Function.Injective u →
        (overgroups u.range).ncard < n → u ∈ Submonoid.closure generators from
      this _ f hf (Nat.lt_succ_self _)
    intro n
    induction n with
    | zero => intro u _ h; omega
    | succ n ih =>
      intro u hu hn
      by_cases hg : u ∈ generators
      · exact Submonoid.subset_closure hg
      have hnt : u.range ≠ ⊤ := fun e => hg ⟨hu,.inl (MonoidHom.range_eq_top.mp e)⟩
      have hnp : ¬ ∀ K ∈ overgroups u.range, K = u.range ∨ K = ⊤ :=
        fun h => hg ⟨hu,.inr ⟨hnt,h⟩⟩
      push Not at hnp
      obtain ⟨K,⟨hle,⟨e⟩⟩,hne,ht⟩ := hnp
      let g : Monoid.End F := K.subtype.comp e.symm.toMonoidHom
      let k : Monoid.End F := e.toMonoidHom.comp (u.codRestrict K (fun x => hle ⟨x,rfl⟩))
      have gi : Function.Injective g := K.subtype_injective.comp e.symm.injective
      have gr : g.range = K := by
        apply le_antisymm
        · rintro _ ⟨x,rfl⟩
          exact (e.symm x).property
        intro x hx
        exact ⟨e ⟨x,hx⟩,congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)⟩
      have gu : g.comp k = u := by
        apply MonoidHom.ext
        intro x
        exact congrArg Subtype.val (e.symm_apply_apply ⟨u x,hle ⟨x,rfl⟩⟩)
      have ki : Function.Injective k := by
        have h : Function.Injective (g.comp k) := gu.symm ▸ hu
        exact fun _ _ he => h (congrArg g he)
      have sg : overgroups g.range ⊂ overgroups u.range := by
        rw [gr]
        refine ⟨fun _ h => ⟨hle.trans h.1,h.2⟩,fun h => hne ?_⟩
        exact le_antisymm (h (show u.range ∈ overgroups u.range from
          ⟨le_rfl,⟨(MonoidHom.ofInjective hu).symm⟩⟩)).1 hle
      have sk : Subgroup.map g '' overgroups k.range ⊂ overgroups u.range := by
        constructor
        · rintro _ ⟨J,⟨hj,⟨ej⟩⟩,rfl⟩
          refine ⟨?_,⟨(J.equivMapOfInjective g gi).symm.trans ej⟩⟩
          rw [← gu,MonoidHom.range_comp]
          exact Subgroup.map_mono hj
        intro h
        have tt : (⊤ : Subgroup F) ∈ overgroups u.range :=
          ⟨le_top,⟨MulEquiv.ofBijective (⊤ : Subgroup F).subtype ⟨Subtype.val_injective,fun x => ⟨⟨x,trivial⟩,rfl⟩⟩⟩⟩
        obtain ⟨J,_,hj⟩ := h tt
        apply ht
        rw [← gr]
        apply top_unique
        rw [← hj]
        rintro _ ⟨x,_,rfl⟩
        exact ⟨x,rfl⟩
      have lg := Set.ncard_lt_ncard sg (fin u hu)
      have lk := Set.ncard_lt_ncard sk (fin u hu)
      rw [Set.ncard_image_of_injective _ (Subgroup.map_injective gi)] at lk
      have eq : u = g * k := gu.symm
      exact eq.symm ▸ Submonoid.mul_mem _ (ih g gi (by omega)) (ih k ki (by omega))
  intro s hs
  let c (i : Fin 2) : F →* Multiplicative ℤ :=
    FreeGroup.lift fun j => Multiplicative.ofAdd (if j = i then 1 else 0)
  let v (i : Fin 2) (x : F) := (c i x).toAdd
  have va (i j) : v i (a j) = if j = i then 1 else 0 := by simp [v,c,a]
  have vm (i x y) : v i (x*y) = v i x + v i y := by simp [v]
  have vi (i x) : v i x⁻¹ = -v i x := by simp [v]
  have lin (f : Monoid.End F) (i : Fin 2) (x : F) :
      v i (f x) = v i (f (a 0)) * v 0 x + v i (f (a 1)) * v 1 x := by
    induction x using FreeGroup.induction_on with
    | C1 => simp [v]
    | of j =>
      change v i (f (a j)) = _ * v 0 (a j) + _ * v 1 (a j)
      fin_cases j <;> norm_num [va]
    | inv_of j h => rw [map_inv,vi,vi,vi,h]; ring
    | mul x y h k => rw [map_mul,vm,vm 0,vm 1,h,k]; ring
  let det (f : Monoid.End F) := (v 0 (f (a 0)) * v 1 (f (a 1)) -
    v 1 (f (a 0)) * v 0 (f (a 1))).natAbs
  have dm (f g : Monoid.End F) : det (f*g) = det f * det g := by
    unfold det
    rw [← Int.natAbs_mul]
    congr 1
    change v 0 (f (g (a 0))) * v 1 (f (g (a 1))) -
      v 1 (f (g (a 0))) * v 0 (f (g (a 1))) = _
    rw [lin f 0 (g (a 0)),lin f 1 (g (a 1)),lin f 1 (g (a 0)),lin f 0 (g (a 1))]
    ring
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (s.sup det + 1)
  have avoid (f : Monoid.End F) (hf : f ∈ Submonoid.closure (s : Set (Monoid.End F))) :
      p ∣ det f → det f = 0 := by
    induction hf using Submonoid.closure_induction with
    | mem f h =>
      have lt : det f < p := lt_of_le_of_lt (Finset.le_sup (f := det) (show f ∈ s from h)) hp
      intro hd
      by_contra hn
      exact lt.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
    | one =>
      have eq : det 1 = 1 := by
        change (v 0 (a 0) * v 1 (a 1) - v 1 (a 0) * v 0 (a 1)).natAbs = 1
        norm_num [va]
      rw [eq]
      exact fun h => (prime.not_dvd_one h).elim
    | mul f g _ _ h k =>
      rw [dm]
      intro hd
      rcases prime.dvd_mul.mp hd with u | u
      · rw [h u,zero_mul]
      rw [k u,mul_zero]
  let r : Fin 2 → F := fun i => if i = 0 then a 0 ^ p else a 1
  let f : Monoid.End F := FreeGroup.lift r
  have f0 : f (a 0) = a 0 ^ p := by
    change FreeGroup.lift r (FreeGroup.of 0) = _
    rw [FreeGroup.lift_apply_of]
    simp [r]
  have f1 : f (a 1) = a 1 := by
    change FreeGroup.lift r (FreeGroup.of 1) = _
    rw [FreeGroup.lift_apply_of]
    simp [r]
  have fi : Function.Injective f := by
    apply rigid
    refine ⟨a 0,a 1,?_⟩
    change f (a 0) * f (a 1) ≠ f (a 1) * f (a 0)
    rw [f0,f1]
    have pos (l : List (Fin 2 × Bool)) (h : ∀ t ∈ l, t.2 = true) :
        FreeGroup.reduce l = l := by
      induction l with
      | nil => rfl
      | cons x xs ih =>
        rw [FreeGroup.reduce.cons,ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
        cases xs with
        | nil => rfl
        | cons y ys => simp [h x (by simp),h y (by simp)]
    intro he
    have H := congrArg FreeGroup.toWord he
    unfold a at H
    rw [FreeGroup.toWord_mul,FreeGroup.toWord_mul,FreeGroup.toWord_of_pow,
      FreeGroup.toWord_of,pos _ (by simp only [List.mem_append,List.mem_replicate,List.mem_singleton]; grind),pos _ (by simp only [List.mem_append,List.mem_replicate,List.mem_singleton]; grind)] at H
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero prime.ne_zero
    rw [hm,List.replicate_succ] at H
    simp at H
  have df : det f = p := by
    have vp (i : Fin 2) : v i (a 0 ^ p) = (p : ℤ) * v i (a 0) := by
      simp [v,map_pow]
    unfold det
    rw [f0,f1,vp,vp]
    norm_num [va]
  have h := avoid f ((hs f).mpr fi)
  rw [df] at h
  exact prime.ne_zero (h dvd_rfl)
