import OMAStatements.S_mo_326218
import Mathlib

/-!
Two independent rows determine both coefficients. In rank one a single
pivot suffices. For the covering statement apply Baire category to the
complements of the proper two-generator spans.
-/

open OMA.S_mo_326218 Module in
theorem OMA.solution : type_of% @OMA.S_mo_326218.main := by
  constructor
  · intro u v x
    constructor
    · rintro ⟨a,b,h⟩ i j k
      exact ⟨a,b,h i,h j,h k⟩
    intro h
    by_cases rank : ∃ i j, u i * v j - u j * v i ≠ 0
    · obtain ⟨i,j,d⟩ := rank
      obtain ⟨a,b,p,q,_⟩ := h i j j
      refine ⟨a,b,fun k => ?_⟩
      obtain ⟨c,e,r,s,t⟩ := h i j k
      have ac : a = c := by
        apply mul_right_cancel₀ d
        linear_combination v j * (p - r) - v i * (q - s)
      have be : b = e := by
        apply mul_right_cancel₀ d
        linear_combination u i * (q - s) - u j * (p - r)
      rw [ac,be,t]
    push Not at rank
    by_cases nz : ∃ i, u i ≠ 0
    · obtain ⟨i,hi⟩ := nz
      refine ⟨x i / u i,0,fun k => ?_⟩
      obtain ⟨a,b,p,q,_⟩ := h i k k
      rw [zero_mul,add_zero,div_mul_eq_mul_div,div_eq_iff hi]
      linear_combination u i * q - u k * p - b * rank i k
    push Not at nz
    by_cases nv : ∃ i, v i ≠ 0
    · obtain ⟨i,hi⟩ := nv
      refine ⟨0,x i / v i,fun k => ?_⟩
      obtain ⟨a,b,p,q,_⟩ := h i k k
      rw [zero_mul,zero_add,div_mul_eq_mul_div,div_eq_iff hi]
      simp only [nz,mul_zero,zero_add] at p q
      linear_combination v i * q - v k * p
    push Not at nv
    refine ⟨0,0,fun i => ?_⟩
    obtain ⟨a,b,p,_⟩ := h i i i
    simpa [nz,nv] using p
  · intro E _ P
    classical
    let _ := LocallyCompactSpace.of_finiteDimensional_of_complete ℂ E
    let W (p : ℕ × ℕ) := Submodule.span ℂ ({P p.1,P p.2} : Set E)
    have mem (p : ℕ × ℕ) (x : E) : x ∈ W p ↔ fits (P p.1) (P p.2) x := by
      unfold W
      rw [Submodule.mem_span_pair]
      exact ⟨fun ⟨a,b,h⟩ => ⟨a,b,fun i => congrFun (congrArg Subtype.val h) i⟩,
        fun ⟨a,b,h⟩ => ⟨a,b,Subtype.ext (funext h)⟩⟩
    have dense (ne : ∀ p, W p ≠ ⊤) : Dense {x : E | ∀ i j, ¬ fits (P i) (P j) x} := by
      have op (p) : IsOpen ((W p : Set E)ᶜ) := (W p).closed_of_finiteDimensional.isOpen_compl
      have dn (p) : Dense ((W p : Set E)ᶜ) := by
        rw [← interior_eq_empty_iff_dense_compl]
        by_contra h
        have nb : Filter.NeBot (nhdsWithin (0 : ℂ) {x : ℂ | IsUnit x}) := by
          simp only [isUnit_iff_ne_zero]
          exact inferInstanceAs (Filter.NeBot (nhdsWithin (0 : ℂ) ({0}ᶜ)))
        exact ne p ((W p).eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr h))
      apply (dense_iInter_of_isOpen op dn).mono
      intro x hx i j h
      exact Set.mem_iInter.mp hx (i,j) ((mem (i,j) x).mpr h)
    constructor
    · constructor
      · intro allx
        by_contra none
        have ne : ∀ p, W p ≠ ⊤ := by
          intro p e
          exact none ⟨p.1,p.2,fun x => (mem p x).mp (by rw [e]; exact Submodule.mem_top)⟩
        obtain ⟨x,hx⟩ := (dense ne).nonempty
        obtain ⟨i,j,hij⟩ := allx x
        exact hx i j hij
      · rintro ⟨i,j,h⟩ x
        exact ⟨i,j,h x⟩
    · intro hd
      apply dense
      intro p e
      let S : Finset E := {P p.1,P p.2}
      have he : Submodule.span ℂ (S : Set E) = ⊤ := by simpa [W,S] using e
      have le : Module.finrank ℂ (Submodule.span ℂ (S : Set E)) ≤ S.card :=
        finrank_span_finset_le_card S
      rw [he,finrank_top] at le
      have bound : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
      omega

