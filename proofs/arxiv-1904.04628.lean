import OMAStatements.S_arxiv_1904_04628
import Mathlib

/-!
Fix a left-invariant linear order. A nonempty product of positive (resp. negative) elements is
positive (resp. negative), so no leaf can occur below a path of positive (resp. negative)
elements; at a branch, w or w⁻¹ has the same sign as the path, so one subtree keeps the path
of one sign. By induction no subtree exists over such a path. The root [w] has one sign.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_04628.main := by
  rintro S G _ eval ⟨w, hw, htree⟩ ⟨order, hinv⟩
  let _ : LinearOrder G := order
  have invpos : ∀ g : G, g < 1 → 1 < g⁻¹ := by
    intro g hg
    have h := hinv g⁻¹ hg
    rwa [inv_mul_cancel, mul_one] at h
  have invneg : ∀ g : G, 1 < g → g⁻¹ < 1 := by
    intro g hg
    have h := hinv g⁻¹ hg
    rwa [inv_mul_cancel, mul_one] at h
  have prodpos : ∀ l : List (FreeGroup S), l ≠ [] → (∀ x ∈ l, 1 < eval x) →
      1 < eval l.prod := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro _ hall
      rw [List.prod_cons, map_mul]
      have ha : 1 < eval a := hall a (List.mem_cons.mpr (Or.inl rfl))
      by_cases ht : t = []
      · rw [ht, List.prod_nil, map_one, mul_one]
        exact ha
      · have h2 := ih ht (fun x hx => hall x (List.mem_cons.mpr (Or.inr hx)))
        calc (1 : G) < eval a := ha
          _ = eval a * 1 := (mul_one _).symm
          _ < eval a * eval t.prod := hinv _ h2
  have prodneg : ∀ l : List (FreeGroup S), l ≠ [] → (∀ x ∈ l, eval x < 1) →
      eval l.prod < 1 := by
    intro l
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons a t ih =>
      intro _ hall
      rw [List.prod_cons, map_mul]
      have ha : eval a < 1 := hall a (List.mem_cons.mpr (Or.inl rfl))
      by_cases ht : t = []
      · rw [ht, List.prod_nil, map_one, mul_one]
        exact ha
      · have h2 := ih ht (fun x hx => hall x (List.mem_cons.mpr (Or.inr hx)))
        calc eval a * eval t.prod < eval a * 1 := hinv _ h2
          _ = eval a := mul_one _
          _ < 1 := ha
  have keypos : ∀ path, OMA.S_arxiv_1904_04628.NonorderingSubtree eval path →
      (∀ x ∈ path, 1 < eval x) → False := by
    intro path h
    induction h with
    | leaf word hne hon hrel =>
      intro hp
      have h1 := prodpos word hne (fun x hx => hp x (hon x hx))
      rw [hrel] at h1
      exact lt_irrefl _ h1
    | branch v hv _ _ ihl ihr =>
      intro hp
      rcases hv.lt_or_gt with hlt | hgt
      · apply ihr
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [map_inv]
          exact invpos _ hlt
        · exact hp x hx'
      · apply ihl
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hgt
        · exact hp x hx'
  have keyneg : ∀ path, OMA.S_arxiv_1904_04628.NonorderingSubtree eval path →
      (∀ x ∈ path, eval x < 1) → False := by
    intro path h
    induction h with
    | leaf word hne hon hrel =>
      intro hp
      have h1 := prodneg word hne (fun x hx => hp x (hon x hx))
      rw [hrel] at h1
      exact lt_irrefl _ h1
    | branch v hv _ _ ihl ihr =>
      intro hp
      rcases hv.lt_or_gt with hlt | hgt
      · apply ihl
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hlt
        · exact hp x hx'
      · apply ihr
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · rw [map_inv]
          exact invneg _ hgt
        · exact hp x hx'
  rcases hw.lt_or_gt with hlt | hgt
  · exact keyneg [w] htree (fun x hx => by
      rw [List.mem_singleton] at hx
      rw [hx]
      exact hlt)
  · exact keypos [w] htree (fun x hx => by
      rw [List.mem_singleton] at hx
      rw [hx]
      exact hgt)
