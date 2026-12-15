import OMAStatements.S_mo_248145
import Mathlib

/-!
Use the universal property of elementary closure, induction on derived length,
and directed unions of finitely generated subgroups. In the infinite product
only finitely many coordinate patterns occur on any finite generating set.
-/

open OMA.S_mo_248145 Subgroup in
theorem OMA.solution : type_of% @OMA.S_mo_248145.main := by
  classical
  have inc (B : ∀ (G : Type) [Group G], Prop) (G : Type) [Group G] (h : B G) :
      ElemClosure B G := by
    intro C b _ _ _ _ _
    exact b G h
  have liftB (B D : ∀ (G : Type) [Group G], Prop)
      (h : ∀ (G : Type) [Group G], B G → ElemClosure D G)
      (G : Type) [Group G] (x : ElemClosure B G) : ElemClosure D G := by
    intro C b i s q e u
    exact x C (fun H _ y => h H y C b i s q e u) i s q e u
  have localImage {G H : Type} [Group G] [Group H] (f : G →* H)
      (hf : Function.Surjective f) (h : IsLocallyFinite G) : IsLocallyFinite H := by
    intro s
    choose g hg using hf
    let t := s.image g
    have ht : f '' (t : Set G) = (s : Set H) := by
      simp [t,Set.image_image,hg]
    have hfin := h t
    rw [← ht, ← MonoidHom.map_closure]
    exact Set.finite_coe_iff.mpr ((Set.finite_coe_iff.mp hfin).image f)
  have localSub {G H : Type} [Group G] [Group H] (f : G →* H)
      (hf : Function.Injective f) (h : IsLocallyFinite H) : IsLocallyFinite G := by
    intro s
    have ht := h (s.image f)
    rw [Finset.coe_image, ← MonoidHom.map_closure] at ht
    exact Finite.of_injective
      (fun x : closure (s : Set G) => (⟨f x, x, x.property, rfl⟩ :
        (closure (s : Set G)).map f))
      fun _ _ he => Subtype.ext (hf (congrArg Subtype.val he))
  have sol (G : Type) [Group G] (h : Group.IsSolvable G) : ElemClosure BaseFA G := by
    obtain ⟨n,hn⟩ := h.solvable
    clear h
    induction n generalizing G with
    | zero =>
      rw [derivedSeries_zero] at hn
      have sub : Subsingleton G := ⟨fun x y => by
        have hx : x ∈ (⊤ : Subgroup G) := mem_top x
        have hy : y ∈ (⊤ : Subgroup G) := mem_top y
        rw [hn,mem_bot] at hx hy
        exact hx.trans hy.symm⟩
      exact inc BaseFA G (.inl inferInstance)
    | succ n ih =>
      have hm : derivedSeries (commutator G) n = ⊥ := by
        rw [← map_subtype_inj,Subgroup.map_bot,← hn]
        clear hn ih
        induction n with
        | zero => rw [derivedSeries_zero,← MonoidHom.range_eq_map,range_subtype,derivedSeries_one]
        | succ n ih => rw [derivedSeries_succ,map_commutator,ih,← derivedSeries_succ]
      intro C b i s q e u
      apply e G (commutator G) (ih _ hm C b i s q e u)
      apply b
      right
      have hab : ∀ x y : Abelianization G, x * y = y * x := fun x y => mul_comm x y
      exact hab
  have loc (G : Type) [Group G] (h : IsLocallyFinite G) : ElemClosure BaseFA G := by
    intro C b _ _ _ _ u
    apply u G (Finset G) (fun s => closure (s : Set G))
    · intro s t
      exact ⟨s ∪ t,closure_mono (by simp),closure_mono (by simp)⟩
    · apply top_unique
      intro x _
      exact (le_iSup (fun s : Finset G => closure (s : Set G)) {x})
        (subset_closure (by simp))
    · exact fun t => b _ (.inl (h t))
  have enlarge (P : ∀ (G : Type) [Group G], Prop)
      (h : ∀ (G : Type) [Group G], P G → ElemClosure BaseFA G)
      (G : Type) [Group G] :
      ElemClosure (fun H _ => BaseFA H ∨ P H) G ↔ ElemClosure BaseFA G := by
    constructor
    · apply liftB
      exact fun H _ y => Or.elim y (inc BaseFA H) (h H)
    · apply liftB
      exact fun H _ y => inc _ H (.inl y)
  let A := Equiv.Perm (Fin 3)
  let x : A := Equiv.swap 0 1
  let y : A := Equiv.swap 1 2
  have xy : x * y ≠ y * x := by decide
  have za : IsZGroup A := by
    apply IsZGroup.of_squarefree
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    change Squarefree (6 : ℕ)
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hd
    have h2 := hp.two_le
    have h6 := Nat.le_of_dvd (by decide : 0 < 6) hd
    have h3 : p < 3 := by nlinarith
    have he : p = 2 := by omega
    subst p
    exact (by decide : ¬ (2 : ℕ) * 2 ∣ 6) hd
  have nonbase (G H : Type) [Group G] [Group H] [Infinite G] (a b : H)
      (hn : a * b ≠ b * a) : ¬ BaseFA (G × H) := by
    rintro (hf|hc)
    · exact not_finite (G × H)
    · exact hn (congrArg Prod.snd (hc (1,a) (1,b)))
  refine ⟨?_,?_,⟨?_,?_,?_,?_⟩,⟨?_,?_,?_,?_⟩,fun G _ => ⟨sol G,loc G⟩,?_⟩
  · intro B
    refine ⟨inc B,fun G _ => ⟨liftB _ B (fun _ _ h => h) G,inc _ G⟩,?_,?_,?_⟩
    · intro G H _ _ f h C b i s q e u
      exact i G H f (h C b i s q e u)
    · intro G _ H h C b i s q e u
      exact s G H (h C b i s q e u)
    · intro G _ H _ h C b i s q e u
      exact q G H (h C b i s q e u)
  · intro B D h
    exact liftB B D fun G _ x => inc D G (h G x)
  · refine ⟨?_,?_,?_⟩
    · intro G H _ _ f h
      rcases h with hf|hc
      · exact .inl (Finite.of_surjective f f.surjective)
      right
      intro a b
      obtain ⟨a,rfl⟩ := f.surjective a
      obtain ⟨b,rfl⟩ := f.surjective b
      rw [← map_mul,← map_mul,hc]
    · intro G _ H h
      rcases h with hf|hc
      · exact .inl inferInstance
      exact .inr fun a b => Subtype.ext (hc a b)
    · intro G _ H _ h
      rcases h with hf|hc
      · exact .inl inferInstance
      right
      intro a b
      obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective H a
      obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective H b
      rw [← map_mul,← map_mul,hc]
  · refine ⟨?_,?_,?_⟩
    · intro G H _ _ f h
      exact (Group.isNilpotent_congr f).mp h
    · intro G _ H h
      infer_instance
    · intro G _ H _ h
      infer_instance
  · refine ⟨?_,?_,?_⟩
    · intro G H _ _ f h
      exact Group.isSolvable_of_surjective (f := f.toMonoidHom) f.surjective
    · intro G _ H h
      infer_instance
    · intro G _ H _ h
      infer_instance
  · refine ⟨?_,?_,?_⟩
    · intro G H _ _ f
      exact localImage f.toMonoidHom f.surjective
    · intro G _ H
      exact localSub H.subtype H.subtype_injective
    · intro G _ H _
      exact localImage _ (QuotientGroup.mk'_surjective H)
  · have hd : IsPGroup 2 (DihedralGroup 4) :=
      IsPGroup.of_card (n := 3) (by rw [Nat.card_eq_fintype_card,DihedralGroup.card]; rfl)
    have hd' := hd.isNilpotent
    exact ⟨inferInstance,nonbase _ _ (DihedralGroup.r 1) (DihedralGroup.sr 0) (by decide)⟩
  · refine ⟨inferInstance,?_,nonbase _ _ x y xy⟩
    intro hn
    have ha : Group.IsNilpotent A := Group.nilpotent_of_surjective
      (MonoidHom.snd (Multiplicative ℤ) A) (fun z => ⟨(1,z),rfl⟩)
    let _ : CommGroup A := IsCyclic.commGroup
    exact xy (mul_comm x y)
  · have hi : Infinite (ℕ → ℤˣ) := by
      apply Infinite.of_injective (fun n : ℕ => fun j : ℕ => if j = n then (1 : ℤˣ) else -1)
      intro a b he
      by_contra hn
      have hh := congrFun he a
      simp only [if_neg hn] at hh
      exact (by decide : (1 : ℤˣ) ≠ -1) hh
    refine ⟨?_,nonbase _ _ x y xy⟩
    intro s
    let p : ℕ → (↥s → ℤˣ) := fun i z => z.val.1 i
    have same {z : (ℕ → ℤˣ) × A} (hz : z ∈ closure (s : Set ((ℕ → ℤˣ) × A)))
        (i j : ℕ) (he : p i = p j) : z.1 i = z.1 j := by
      induction hz using Subgroup.closure_induction with
      | mem w hw => exact congrFun he ⟨w,hw⟩
      | one => rfl
      | mul a b _ _ ha hb => exact congrArg₂ (· * ·) ha hb
      | inv a _ ha => exact congrArg Inv.inv ha
    let r : Set.range p → ℕ := fun t => t.property.choose
    apply Finite.of_injective (fun z : closure (s : Set ((ℕ → ℤˣ) × A)) =>
      (fun t : Set.range p => z.val.1 (r t), z.val.2))
    intro a b he
    have hs := congrArg Prod.snd he
    have hf := congrArg Prod.fst he
    apply Subtype.ext
    refine Prod.ext (funext fun i => ?_) hs
    let t : Set.range p := ⟨p i,i,rfl⟩
    have ht : p (r t) = p i := t.property.choose_spec
    exact (same a.property _ _ ht).symm.trans
      ((congrFun hf t).trans (same b.property _ _ ht))
  · exact ⟨fun _ => inferInstance,Equiv.Perm.not_isSolvable_fin_5⟩
  · intro G _
    exact ⟨enlarge (fun H _ => Group.IsNilpotent H) (fun H _ _ => sol H inferInstance) G,
      enlarge _ sol G,enlarge _ loc G⟩
