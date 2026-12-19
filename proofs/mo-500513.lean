import OMAStatements.S_mo_500513
import Mathlib

/-!
The two parameters above the node reduce to one after deleting 1. Global locally constant sections are constant, while local representatives can be changed near 1 independently.
-/

open OMA.S_mo_500513 Topology in
theorem OMA.solution : type_of% @OMA.S_mo_500513.main := by
  classical
  have hn (t : ℂ) : ∃ u : Y, nu u = nu t := by
    by_cases h : t = 1
    · exact ⟨⟨0,zero_ne_one⟩,by simp [nu,h]⟩
    exact ⟨⟨t,h⟩,rfl⟩
  have hs (Z : Set Y) : saturation Z = {p | p.1 ∈ (fun t : Y => nu t) '' Z} := by
    ext p
    constructor
    · rintro ⟨t,ht,a,rfl⟩
      exact ⟨t,ht,rfl⟩
    · rintro ⟨t,ht,h⟩
      exact ⟨t,ht,p.2-t,Prod.ext h (by simp [shift,graph])⟩
  have hall (p : Ambient) (hp : p.1 ∈ Set.range nu) : ∃ t : Y, nu t = p.1 := by
    obtain ⟨s,h⟩ := hp
    obtain ⟨u,hu⟩ := hn s
    exact ⟨u,hu.trans h⟩
  refine ⟨?_,?_,?_,⟨fun _ => 1,⟨fun _ _ => Filter.Eventually.of_forall fun _ => rfl,
    by simp⟩,by intro h; exact one_ne_zero (congrFun h 0)⟩,?_,?_⟩
  · intro p a h
    exact add_left_cancel ((congrArg Prod.snd h).trans (add_zero p.2).symm)
  · intro p hp
    obtain ⟨t,ht⟩ := hall p hp
    refine ⟨t,⟨p.2-t,Prod.ext ht (by simp [shift,graph])⟩,?_⟩
    rintro u ⟨a,ha⟩
    have e : nu u = nu t := (congrArg Prod.fst ha).trans ht.symm
    apply Subtype.ext
    have h : (u : ℂ) * (u-1) = (t : ℂ) * (t-1) := congrArg Prod.fst e
    have k : (u : ℂ) * (u * (u-1)) = (t : ℂ) * (t * (t-1)) := congrArg Prod.snd e
    rw [h] at k
    by_cases z : (t : ℂ) * (t-1) = 0
    · exact ((mul_eq_zero.mp (h.trans z)).resolve_right (sub_ne_zero.mpr u.property)).trans
        ((mul_eq_zero.mp z).resolve_right (sub_ne_zero.mpr t.property)).symm 
    exact mul_right_cancel₀ z k
  · intro Z h
    rw [hs]
    rcases h with h|rfl
    · exact Or.inl ⟨_,h.image (fun t : Y => nu t),rfl⟩
    right
    ext p
    exact ⟨fun ⟨t,_,ht⟩ => ⟨t,ht⟩,fun h => by
      obtain ⟨t,ht⟩ := hall p h
      exact ⟨t,Set.mem_univ _,ht⟩⟩
  · intro g hg
    have hc : IsClopen {x | g x = g 0} := by
      constructor
      · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
        intro x hx
        exact (hg.1 x (Set.mem_univ _)).mono fun y hy => fun he => hx (hy.symm.trans he)
      · rw [isOpen_iff_mem_nhds]
        intro x hx
        exact (hg.1 x (Set.mem_univ _)).mono fun y hy => hy.trans hx
    have ha := hc.eq_univ ⟨0,rfl⟩
    have eq (x : ℂ) : g x = g 0 := Set.eq_univ_iff_forall.mp ha x
    funext x
    change g x = 0
    rw [eq]
    linear_combination (1/2 : ℂ) * (hg.2 (Set.mem_univ _) - eq 1)
  · intro W _ f
    suffices ∀ ε η : ℂ, along ε W f → along η W f from ⟨this _ _,this _ _⟩
    intro ε η h t ht
    obtain ⟨U,_,_,hu,g,hg,he⟩ := h t ht
    have hf : ∀ᶠ s in 𝓝 t, f s = f t := by
      filter_upwards [he, (continuous_subtype_val.continuousAt (x := t)).eventually
        (hg.1 t hu)] with s h1 h2
      exact h1.trans (h2.trans he.self_of_nhds.symm)
    obtain ⟨A,B,ha,hb,h0,h1,hd⟩ := t2_separation (zero_ne_one : (0 : ℂ) ≠ 1)
    by_cases z : (t : ℂ) = 0
    · let k := fun x : ℂ => if x ∈ A then f t else η * f t
      have ka (x : ℂ) (hx : x ∈ A) : k x = f t := if_pos hx
      have kb (x : ℂ) (hx : x ∈ B) : k x = η * f t :=
        if_neg (fun ha => Set.disjoint_left.mp hd ha hx)
      refine ⟨A ∪ B,ha.union hb,iff_of_true (.inl h0) (.inr h1),.inl (by rw [z]; exact h0),k,⟨?_,?_⟩,?_⟩
      · rintro x (hx|hx)
        · exact Filter.eventually_of_mem (ha.mem_nhds hx) fun y hy => (ka y hy).trans (ka x hx).symm
        · exact Filter.eventually_of_mem (hb.mem_nhds hx) fun y hy => (kb y hy).trans (kb x hx).symm
      · intro _
        rw [kb 1 h1,ka 0 h0]
      · filter_upwards [hf,continuous_subtype_val.continuousAt.preimage_mem_nhds
          (ha.mem_nhds (show (t : ℂ) ∈ A by rw [z]; exact h0))] with s hfs hs
        exact hfs.trans (ka s hs).symm
    · refine ⟨({0,1} : Set ℂ)ᶜ, ((Set.finite_singleton (1 : ℂ)).insert 0).isClosed.isOpen_compl,
        by simp,by simp [z,t.property],fun _ => f t,⟨fun _ _ => Filter.Eventually.of_forall fun _ => rfl,by simp⟩,hf⟩
