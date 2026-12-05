import OMAStatements.S_mo_132674
import Mathlib

/-!
SamePair is an equivalence relation. A local product chart at t gives, for every s in an open
neighbourhood U of t, a homeomorphism of fibres preserving D. The complement of the finite set E
is connected (countable complement in ℂ), so the induction principle on preconnected sets gives (A).
For (B), the open neighbourhood of t₀ meets the dense set Eᶜ; chain through such a point.
-/

theorem OMA.solution : type_of% @OMA.S_mo_132674.main := by
  intro X _ f D E hE hchart
  have hsymm : ∀ {a b : ℂ}, OMA.S_mo_132674.SamePair f D a b →
      OMA.S_mo_132674.SamePair f D b a := by
    intro a b h
    obtain ⟨e, he⟩ := h
    refine ⟨e.symm, fun y => ?_⟩
    have := he (e.symm y)
    rw [e.apply_symm_apply] at this
    exact this.symm
  have htrans : ∀ {a b c : ℂ}, OMA.S_mo_132674.SamePair f D a b →
      OMA.S_mo_132674.SamePair f D b c → OMA.S_mo_132674.SamePair f D a c := by
    intro a b c h1 h2
    obtain ⟨e₁, he₁⟩ := h1
    obtain ⟨e₂, he₂⟩ := h2
    exact ⟨e₁.trans e₂, fun x => (he₁ x).trans (he₂ (e₁ x))⟩
  have hL : ∀ t, OMA.S_mo_132674.PairChart f D t → ∃ U : Set ℂ, IsOpen U ∧ t ∈ U ∧
      ∀ s ∈ U, OMA.S_mo_132674.SamePair f D s t := by
    intro t ht
    obtain ⟨U, hU, htU, e, he1, he2⟩ := ht
    refine ⟨U, hU, htU, fun s hs => ?_⟩
    have hx' : ∀ x : (f ⁻¹' {s} : Set X), x.1 ∈ f ⁻¹' U := fun x => by
      have hxs : f x.1 = s := x.2
      show f x.1 ∈ U
      rw [hxs]
      exact hs
    have hy' : ∀ y : (f ⁻¹' {t} : Set X), (e.symm (⟨s, hs⟩, y)).1 ∈ f ⁻¹' {s} := fun y => by
      show f (e.symm (⟨s, hs⟩, y)).1 = s
      have := he1 (e.symm (⟨s, hs⟩, y))
      rw [e.apply_symm_apply] at this
      exact this.symm
    refine ⟨{ toFun := fun x => (e ⟨x.1, hx' x⟩).2
              invFun := fun y => ⟨(e.symm (⟨s, hs⟩, y)).1, hy' y⟩
              left_inv := ?_
              right_inv := ?_
              continuous_toFun := ?_
              continuous_invFun := ?_ }, fun x => he2 ⟨x.1, hx' x⟩⟩
    · intro x
      have hxs : f x.1 = s := x.2
      have h1 : ((⟨s, hs⟩ : U), (e ⟨x.1, hx' x⟩).2) = e ⟨x.1, hx' x⟩ := by
        refine Prod.ext (Subtype.ext ?_) rfl
        rw [he1]
        exact hxs.symm
      apply Subtype.ext
      show (e.symm (⟨s, hs⟩, (e ⟨x.1, hx' x⟩).2)).1 = x.1
      rw [h1, e.symm_apply_apply]
    · intro y
      have h2 : (⟨(e.symm (⟨s, hs⟩, y)).1, hx' ⟨_, hy' y⟩⟩ : (f ⁻¹' U : Set X)) =
          e.symm (⟨s, hs⟩, y) := Subtype.ext rfl
      show (e ⟨(e.symm (⟨s, hs⟩, y)).1, hx' ⟨_, hy' y⟩⟩).2 = y
      rw [h2, e.apply_symm_apply]
    · exact continuous_snd.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))
    · exact (continuous_subtype_val.comp
        (e.symm.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _
  have hconn : IsPreconnected Eᶜ :=
    (hE.countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hA : ∀ s ∉ E, ∀ t ∉ E, OMA.S_mo_132674.SamePair f D s t := by
    intro s hs t ht
    refine hconn.induction₂ (OMA.S_mo_132674.SamePair f D) (fun x hx => ?_)
      (fun _ _ _ _ _ _ h1 h2 => htrans h1 h2) (fun _ _ _ _ h => hsymm h) hs ht
    obtain ⟨U, hU, hxU, hU'⟩ := hL x (hchart x hx)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU)] with y hy
    exact hsymm (hU' y hy)
  refine ⟨hA, fun t₀ h0 t ht => ?_⟩
  obtain ⟨U, hU, h0U, hU'⟩ := hL t₀ h0
  obtain ⟨s, hsU, hsE⟩ := (hE.countable.dense_compl ℝ).inter_open_nonempty U hU ⟨t₀, h0U⟩
  exact htrans (hsymm (hU' s hsU)) (hA s hsE t ht)
