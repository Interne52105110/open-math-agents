import OMAStatements.S_mo_351100
import Mathlib

/-!
Below height one, choose an intermediate cutoff. The compact lower slab has closed image, and its union with the closed upper region contains the dense image of the whole cylinder.
-/

open OMA.S_mo_351100 in
theorem OMA.solution : type_of% @OMA.S_mo_351100.main := by
  intro S _ _ _
  let X := S × Set.Ico (0 : ℝ) 1
  let h : StoneCech X → ℝ := fun x => (betaProjSnd S x).val
  have hc : Continuous h := continuous_subtype_val.comp (continuous_stoneCechExtend _)
  have he (p : X) : h (stoneCechUnit p) = p.2.val := by
    have hp : Continuous (projSnd S) :=
      (continuous_subtype_val.comp continuous_snd).subtype_mk _
    exact congrArg Subtype.val (stoneCechExtend_stoneCechUnit hp p)
  ext x
  change betaProjSnd S x = ⟨1, _⟩ ↔ x ∉ Set.range (stoneCechUnit : X → StoneCech X)
  constructor
  · rintro hx ⟨p, rfl⟩
    exact p.2.property.2.ne ((he p).symm.trans (congrArg Subtype.val hx))
  · intro hx
    apply Subtype.ext
    change h x = 1
    by_contra hn
    obtain ⟨c, hxc, hc1⟩ := exists_between (lt_of_le_of_ne (betaProjSnd S x).property.2 hn)
    let f : S × Set.Icc (0 : ℝ) c → X :=
      fun p => (p.1, ⟨p.2.val, p.2.property.1, p.2.property.2.trans_lt hc1⟩)
    have hf : Continuous f := continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    have hcl := (isCompact_range (continuous_stoneCechUnit.comp hf)).isClosed.union
      (isClosed_le (continuous_const (y := c)) hc)
    have sub : Set.range (stoneCechUnit : X → StoneCech X) ⊆
        Set.range (stoneCechUnit ∘ f) ∪ {y | c ≤ h y} := by
      rintro _ ⟨p, rfl⟩
      rcases le_total p.2.val c with hp | hp
      · exact Or.inl ⟨(p.1, ⟨p.2.val, p.2.property.1, hp⟩), rfl⟩
      · exact Or.inr (hp.trans (he p).symm.le)
    rcases closure_minimal sub hcl (denseRange_stoneCechUnit x) with ⟨p, hp⟩ | hp
    · exact hx ⟨f p, hp⟩
    · exact hxc.not_ge hp
