import OMAStatements.S_mo_57046
import Mathlib

/-!
Split successive kernels and combine stable bases. Cyclicity of trace forces the idempotent to be a difference of natural casts, contradicting its two field images.
-/

set_option maxHeartbeats 5500000 in
open OMA.S_mo_57046 in
theorem OMA.solution : type_of% @OMA.S_mo_57046.main := by
  have lin {R M N : Type} [CommRing R] [AddCommGroup M] [AddCommGroup N]
      [Module R M] [Module R N] (f : M → N) (h : IsRLinear R f) :
      ∃ g : M →ₗ[R] N, ∀ x, g x = f x :=
    ⟨{ toFun := f, map_add' := h.1, map_smul' := h.2 },fun _ => rfl⟩
  have proj (R P : Type) [CommRing R] [AddCommGroup P] [Module R P] :
      IsProjectiveMod R P ↔ Module.Projective R P := by
    constructor
    · intro h
      apply Module.Projective.of_lifting_property
      intro M N _ _ _ _ f g hf
      obtain ⟨s,hs,he⟩ := h M N f g ⟨map_add f,map_smul f⟩ hf ⟨map_add g,map_smul g⟩
      obtain ⟨S,H⟩ := lin s hs
      exact ⟨S,LinearMap.ext fun x => (congrArg f (H x)).trans (he x)⟩
    · intro h M N _ _ _ _ f g hf hs hg
      obtain ⟨F,H⟩ := lin f hf
      obtain ⟨G,K⟩ := lin g hg
      obtain ⟨s,e⟩ := Module.projective_lifting_property F G (by rwa [show ⇑F = f from funext H])
      exact ⟨s,⟨map_add s,map_smul s⟩,fun p =>
        (H _).symm.trans ((LinearMap.congr_fun e p).trans (K p))⟩
  have stable (R P : Type) [CommRing R] [AddCommGroup P] [Module R P] :
      IsStablyFree R P ↔ ∃ m n : ℕ, Nonempty ((P × (Fin m → R)) ≃ₗ[R] (Fin n → R)) := by
    constructor
    · rintro ⟨m,n,f,g,h,a,b,_,_,l,r⟩
      exact ⟨m,n,⟨{ toFun := fun x => f x.1 x.2
                    invFun := fun y => (g y,h y)
                    left_inv := fun x => Prod.ext (l _ _).1 (l _ _).2
                    right_inv := r
                    map_add' := fun x y => a _ _ _ _
                    map_smul' := fun c x => b _ _ _ }⟩⟩
    · rintro ⟨m,n,⟨E⟩⟩
      refine ⟨m,n,fun p v => E (p,v),fun y => (E.symm y).1,fun y => (E.symm y).2,
        fun p q v w => map_add E (p,v) (q,w),fun r p v => map_smul E r (p,v),?_,?_,?_,?_⟩
      · intro x y; simp
      · intro r x; simp
      · intro p v; simp
      · intro w; simp
  have solve (R P : Type) [CommRing R] [AddCommGroup P] [Module R P]
      (hp : IsProjectiveMod R P) (r : ℕ) (m : Fin r → ℕ)
      (h : HasFreeResolution R P r m) : IsStablyFree R P := by
    cases subsingleton_or_nontrivial R with
    | inl hR =>
      have : Subsingleton P := Module.subsingleton R P
      exact (stable R P).mpr ⟨0,0,⟨LinearEquiv.ofBijective 0
        ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩⟩⟩
    | inr hR =>
      induction r generalizing P with
      | zero =>
        rw [HasFreeResolution] at h
        have : Subsingleton P := ⟨fun x y => (h x).trans (h y).symm⟩
        exact (stable R P).mpr ⟨0,0,⟨LinearEquiv.ofBijective 0
          ⟨fun _ _ _ => Subsingleton.elim _ _,fun _ => ⟨0,Subsingleton.elim _ _⟩⟩⟩⟩
      | succ r ih =>
        have step : ∃ f : (Fin (m 0) → R) →ₗ[R] P, Function.Surjective f ∧
            HasFreeResolution R (LinearMap.ker f) r (fun i => m i.succ) := by
          cases r with
          | zero =>
            rw [HasFreeResolution] at h
            obtain ⟨d,hd,hs,hk⟩ := h
            obtain ⟨f,H⟩ := lin d hd
            refine ⟨f,by rwa [show ⇑f = d from funext H],?_⟩
            rw [HasFreeResolution]
            exact fun x => Subtype.ext (hk x ((H x).symm.trans x.property))
          | succ r =>
            rw [HasFreeResolution] at h
            obtain ⟨d,ds,hd,hl,hs,hk,he,hj⟩ := h
            obtain ⟨f,H⟩ := lin d hd
            let g : (Fin (m 1) → R) → LinearMap.ker f := fun x =>
              ⟨ds 0 x,(H _).trans ((hk _).mpr ⟨x,rfl⟩)⟩
            have hg : IsRLinear R g :=
              ⟨fun x y => Subtype.ext ((hl 0).1 x y),fun c x => Subtype.ext ((hl 0).2 c x)⟩
            have sur : ∀ y, ∃ x, g x = y := by
              intro y
              obtain ⟨x,e⟩ := (hk y).mp ((H y).symm.trans y.property)
              exact ⟨x,Subtype.ext e⟩
            refine ⟨f,by rwa [show ⇑f = d from funext H],?_⟩
            cases r with
            | zero =>
              rw [HasFreeResolution]
              exact ⟨g,hg,sur,fun x e => hj x (congrArg Subtype.val e)⟩
            | succ r =>
              rw [HasFreeResolution]
              refine ⟨g,fun i => ds i.succ,hg,fun i => hl i.succ,sur,?_,
                fun i => he i.succ,hj⟩
              intro x
              exact ⟨fun e => (he 0 x).mp (congrArg Subtype.val e),
                fun e => Subtype.ext ((he 0 x).mpr e)⟩
        obtain ⟨f,hs,ht⟩ := step
        have := (proj R P).mp hp
        obtain ⟨s,he⟩ := Module.projective_lifting_property f LinearMap.id hs
        have se (p : P) : f (s p) = p := LinearMap.congr_fun he p
        let K := LinearMap.ker f
        let t : (Fin (m 0) → R) →ₗ[R] K :=
          (LinearMap.id - s.comp f).codRestrict K (fun x => by
            change f (x - s (f x)) = 0
            rw [map_sub,se,sub_self])
        have tp : Module.Projective R K := Module.Projective.of_split K.subtype t (by
          apply LinearMap.ext
          intro x
          apply Subtype.ext
          change x.val - s (f x.val) = x.val
          rw [show f x.val = 0 from x.property,map_zero,sub_zero])
        obtain ⟨a,b,⟨E⟩⟩ := (stable R K).mp (ih K ((proj R K).mpr tp) _ ht)
        let D : (P × K) ≃ₗ[R] (Fin (m 0) → R) :=
          LinearEquiv.ofBijective (s.coprod K.subtype) (by
            constructor
            · apply (injective_iff_map_eq_zero _).mpr
              rintro ⟨p,x⟩ h
              change s p + x.val = 0 at h
              have z := congrArg f h
              rw [map_add,se,show f x.val = 0 from x.property,add_zero,map_zero] at z
              subst p
              rw [map_zero,zero_add] at h
              exact Prod.ext rfl (Subtype.ext h)
            · exact fun x => ⟨(f x,t x),show s (f x) + (x - s (f x)) = x by abel⟩)
        let T := (Fin (m 0) → R) × (Fin a → R)
        exact (stable R P).mpr ⟨b,Module.finrank R T,⟨
          ((LinearEquiv.refl R P).prodCongr E.symm).trans
            ((LinearEquiv.prodAssoc R P K (Fin a → R)).symm.trans
            ((D.prodCongr (LinearEquiv.refl R _)).trans (Module.finBasis R T).equivFun))⟩⟩
  refine ⟨?_,?_,solve,?_⟩
  · intro A _ x y h g
    refine ⟨fun c e => h c e.2,?_⟩
    intro a b
    constructor
    · intro e
      obtain ⟨c,rfl⟩ := g a b e
      exact ⟨c,sub_eq_zero.mp (h _ (by linear_combination e)),rfl⟩
    · rintro ⟨c,rfl,rfl⟩
      ring
  · intro k _ h
    refine ⟨?_,?_,fun a => by simp [ktDiff]⟩
    · intro n a
      by_cases e : n % 2 = 0
      · simp [ktDiff,e,show (n+1)%2 ≠ 0 by omega]
      · simp [ktDiff,e]
    · intro n a hn
      by_cases e : n % 2 = 0
      · simp [ktDiff,ktHomotopy,e,show (n-1)%2 = 1 by omega,
          show (n-1)/2+1 = n/2 by omega,h (n/2) (by omega)]
      · simp [ktDiff,ktHomotopy,show n%2 = 1 by omega,show (n+1)%2 = 0 by omega,
          show (n+1)/2 = n/2+1 by omega]
        have z := h (n/2+1) (by omega)
        rw [Nat.cast_add,Nat.cast_one] at z
        exact mul_inv_cancel_left₀ z a
  · intro B k P _ _ _ _ e φ ψ i p hφ hψ ho hz hi hp hpi hip
    obtain ⟨I,hi'⟩ := lin i hi
    obtain ⟨J,hp'⟩ := lin p hp
    have pr := (proj B P).mpr (Module.Projective.of_split I J (by
      apply LinearMap.ext
      intro x
      simp [hp',hi',hpi]))
    have no : ¬ IsStablyFree B P := by
      intro h
      obtain ⟨m,n,⟨E⟩⟩ := (stable B P).mp h
      let F := Fin m → B
      let G := Fin n → B
      let a : B →ₗ[B] G := E.toLinearMap.comp ((LinearMap.inl B P F).comp J)
      let b : G →ₗ[B] B := I.comp ((LinearMap.fst B P F).comp E.symm.toLinearMap)
      let c : F →ₗ[B] G := E.toLinearMap.comp (LinearMap.inr B P F)
      let d : G →ₗ[B] F := (LinearMap.snd B P F).comp E.symm.toLinearMap
      have u : a.comp b + c.comp d = LinearMap.id := by
        apply LinearMap.ext
        intro x
        change E (J (I (E.symm x).1),0) + E (0,(E.symm x).2) = x
        rw [hp',hi',hpi,← map_add]
        simp
      have v : d.comp c = LinearMap.id := by
        apply LinearMap.ext
        intro x
        exact congrArg Prod.snd (E.symm_apply_apply (0,x))
      have w : b.comp a = e • (LinearMap.id : B →ₗ[B] B) := by
        apply LinearMap.ext
        intro x
        change I (E.symm (E (J x,0))).1 = e*x
        rw [E.symm_apply_apply,hi',hp',hip]
      have cast (f : B → k) (hf : IsRingHom f) (j : ℕ) : f j = j := by
        induction j with
        | zero =>
          simp only [Nat.cast_zero]
          have z := hf.2.1 0 0
          rw [zero_add] at z
          exact (add_eq_left.mp z.symm)
        | succ j ih => rw [Nat.cast_succ,hf.2.1,ih,hf.1,Nat.cast_succ]
      have : Nontrivial B := ⟨⟨1,0,fun h => by
        have h0 := cast φ hφ 0
        simp only [Nat.cast_zero] at h0
        exact one_ne_zero (hφ.1.symm.trans ((congrArg φ h).trans h0))⟩⟩
      have z := congrArg (LinearMap.trace B G) u
      rw [map_add,LinearMap.trace_comp_comm',LinearMap.trace_comp_comm' d c,w,v,
        map_smul,LinearMap.trace_id,LinearMap.trace_id,LinearMap.trace_id,
        Module.finrank_self,Nat.cast_one,smul_eq_mul,mul_one] at z
      have x := congrArg φ z
      have y := congrArg ψ z
      rw [hφ.2.1,ho,cast φ hφ,cast φ hφ] at x
      rw [hψ.2.1,hz,cast ψ hψ,cast ψ hψ] at y
      exact one_ne_zero (add_right_cancel (x.trans y.symm))
    exact ⟨pr,no,fun r m h => no (solve B P pr r m h)⟩
