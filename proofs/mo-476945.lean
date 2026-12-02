import OMAStatements.S_mo_476945
import Mathlib

/-!
If the bijection and its inverse are continuous, local minima are transported in both directions
by composing the neighbourhood filters. Conversely, test the hypothesis on the function equal to
0 on a given neighbourhood and to -1 outside: it has a local minimum at the centre, and the
transported local minimum says that the preimage of the neighbourhood is a neighbourhood.
-/

theorem OMA.solution : type_of% @OMA.S_mo_476945.main := by
  intro X Y _ _ e
  classical
  constructor
  · intro h
    constructor
    · rw [continuous_iff_continuousAt]
      intro x
      rw [ContinuousAt, Filter.tendsto_def]
      intro V hV
      obtain ⟨g, hgdef⟩ : ∃ g : X → ℝ, ∀ z, g z = if e z ∈ V then 0 else -1 :=
        ⟨fun z => if e z ∈ V then 0 else -1, fun z => rfl⟩
      have hgV : ∀ w ∈ V, (g ∘ e.symm) w = 0 := fun w hw => by
        rw [Function.comp_apply, hgdef, e.apply_symm_apply, if_pos hw]
      have hg : IsLocalMin (g ∘ e.symm) (e x) :=
        Filter.Eventually.mono hV fun w hw =>
          le_of_eq ((hgV (e x) (mem_of_mem_nhds hV)).trans (hgV w hw).symm)
      have hgx : IsLocalMin g x := (h g x).mpr hg
      show ∀ᶠ z in nhds x, e z ∈ V
      refine Filter.Eventually.mono hgx fun z hz => ?_
      by_contra hzV
      have h1 : g z = -1 := by rw [hgdef, if_neg hzV]
      have h2 : g x = 0 := by rw [hgdef, if_pos (mem_of_mem_nhds hV)]
      rw [h1, h2] at hz
      norm_num at hz
    · rw [continuous_iff_continuousAt]
      intro y
      rw [ContinuousAt, Filter.tendsto_def]
      intro U hU
      obtain ⟨f, hfdef⟩ : ∃ f : X → ℝ, ∀ z, f z = if z ∈ U then 0 else -1 :=
        ⟨fun z => if z ∈ U then 0 else -1, fun z => rfl⟩
      have hfU : ∀ z ∈ U, f z = 0 := fun z hz => by rw [hfdef, if_pos hz]
      have hf : IsLocalMin f (e.symm y) :=
        Filter.Eventually.mono hU fun z hz =>
          le_of_eq ((hfU (e.symm y) (mem_of_mem_nhds hU)).trans (hfU z hz).symm)
      have hf' := (h f (e.symm y)).mp hf
      rw [e.apply_symm_apply] at hf'
      show ∀ᶠ w in nhds y, e.symm w ∈ U
      refine Filter.Eventually.mono hf' fun w hw => ?_
      by_contra hwU
      have h1 : (f ∘ e.symm) w = -1 := by rw [Function.comp_apply, hfdef, if_neg hwU]
      have h2 : (f ∘ e.symm) y = 0 := by
        rw [Function.comp_apply]
        exact hfU _ (mem_of_mem_nhds hU)
      rw [h1, h2] at hw
      norm_num at hw
  · rintro ⟨he, hes⟩ f x
    constructor
    · intro hf
      have hc : ContinuousAt e.symm (e x) := hes.continuousAt
      rw [ContinuousAt, e.symm_apply_apply] at hc
      have h2 := hc.eventually hf
      show ∀ᶠ w in nhds (e x), (f ∘ e.symm) (e x) ≤ (f ∘ e.symm) w
      refine Filter.Eventually.mono h2 fun w hw => ?_
      show f (e.symm (e x)) ≤ f (e.symm w)
      rw [e.symm_apply_apply]
      exact hw
    · intro hf
      have ht : Filter.Tendsto e (nhds x) (nhds (e x)) := he.continuousAt
      have h2 := ht.eventually hf
      show ∀ᶠ z in nhds x, f x ≤ f z
      refine Filter.Eventually.mono h2 fun z hz => ?_
      have hz' : f (e.symm (e x)) ≤ f (e.symm (e z)) := hz
      rw [e.symm_apply_apply, e.symm_apply_apply] at hz'
      exact hz'
