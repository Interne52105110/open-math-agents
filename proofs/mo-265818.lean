import OMAStatements.S_mo_265818
import Mathlib

/-!
A subgroup of index two is normal, so the class of `x` in `E` comes from a class of `G` exactly when
`x ∈ G`. This gives (i). For (ii), an element of odd order `2m+1` equals `(x^2)^(m+1)`, and squares lie
in a subgroup of index two, so `x ∈ G`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_265818.main := by
  intro E _ _ G hG
  have hN : G.Normal := Subgroup.normal_of_index_eq_two hG
  have K : ∀ x : E, ConjClasses.mk x ∈ Set.range (ConjClasses.map G.subtype) ↔ x ∈ G := by
    intro x
    constructor
    · rintro ⟨c, hc⟩
      obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
      have h1 : ConjClasses.mk (g : E) = ConjClasses.mk x := hc
      obtain ⟨d, hd⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h1)
      rw [← hd]
      exact hN.conj_mem _ g.2 d
    · intro hx
      exact ⟨ConjClasses.mk ⟨x, hx⟩, rfl⟩
  have hi : OMA.S_mo_265818.outerColumns G = (Set.range (ConjClasses.map G.subtype))ᶜ := by
    ext c
    obtain ⟨x, rfl⟩ := ConjClasses.mk_surjective c
    constructor
    · rintro ⟨y, hy, hyx⟩
      rw [Set.mem_compl_iff, ← hyx, K]
      exact hy
    · intro hc
      rw [Set.mem_compl_iff, K] at hc
      exact ⟨x, hc, rfl⟩
  refine ⟨hi, ?_⟩
  intro x hx
  obtain ⟨m, hm⟩ := hx
  have hxG : x ∈ G := by
    have h1 : x ^ (2 * m + 1) = 1 := hm ▸ pow_orderOf_eq_one x
    have h2 : x = (x ^ 2) ^ (m + 1) := by
      rw [← pow_mul, show 2 * (m + 1) = (2 * m + 1) + 1 by ring, pow_succ, h1, one_mul]
    rw [h2]
    exact G.pow_mem (Subgroup.sq_mem_of_index_two hG x) _
  have hr := (K x).mpr hxG
  refine ⟨hr, ?_⟩
  rw [hi]
  exact fun h => h hr
