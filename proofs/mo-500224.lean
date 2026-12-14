import OMAStatements.S_mo_500224
import Mathlib

/-!
Choose an interior point within the proposed radius of a nontrivially paired side.
The interior glue class is a singleton, but the fiber over the side must include
a point in another copy.
-/

open OMA.S_mo_500224 in
theorem OMA.solution : type_of% @OMA.S_mo_500224.main := by
  rintro P ⟨s, hs⟩ ⟨r, hr, h⟩
  have side : ∀ t : {t // t ∈ P.sides}, ∀ z ∈ t.val, z ∈ frontier P.region := by
    intro t z hz
    rw [P.frontier_eq]
    exact Set.mem_iUnion₂.mpr ⟨t.val, t.property, hz⟩
  have other : ∀ t : {t // t ∈ P.sides}, ∀ z ∈ t.val, P.pair t z ∈ frontier P.region :=
    fun t z hz => side ⟨_, P.image_is_side t⟩ _ ⟨z, hz, rfl⟩
  obtain ⟨z, hz⟩ := P.nonempty_side _ s.property
  obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.mp
    (frontier_subset_closure (side s z hz)) r hr
  let X : ↥(closure P.region) := ⟨x, subset_closure hx⟩
  let c : P.Point := (1, X)
  have out : c.2.val ∉ frontier P.region := by
    rw [P.isOpen_region.frontier_eq]
    exact fun hc => hc.2 hx
  have iso : ∀ a b : P.Point, Relation.EqvGen P.Step a b → (a = c ↔ b = c) := by
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨t, ht, _, he⟩ := hab
      constructor
      · rintro rfl
        exact (out (side t _ ht)).elim
      · rintro rfl
        exact (out (he.symm ▸ other t _ ht)).elim
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ i j => exact i.trans j
  let a : P.Point := (1, ⟨z, frontier_subset_closure (side s z hz)⟩)
  let g : P.group := ⟨P.pair s, Subgroup.subset_closure (Set.mem_range_self s)⟩
  let b : P.Point := (g⁻¹, ⟨P.pair s z, frontier_subset_closure (other s z hz)⟩)
  have step : P.Step a b := ⟨s, hz, (one_mul _).symm, rfl⟩
  have ball : z ∈ Metric.ball X.val r := Metric.mem_ball.mpr hd
  obtain ⟨d, ed⟩ := (h X).2.2 z ball
  have ha : a ∈ P.glueClass d := by
    rw [← ed]
    exact ⟨⟨c, .refl _, rfl, ball⟩, rfl⟩
  have hb : b ∈ P.glueClass d := Relation.EqvGen.trans _ _ _ ha (.rel _ _ step)
  rw [← ed] at hb
  obtain ⟨e, he, hbe, _⟩ := hb.1
  have ec : e = c := (iso c e he).mp rfl
  rw [ec] at hbe
  change g⁻¹ = 1 at hbe
  exact hs (congrArg Subtype.val (inv_eq_one.mp hbe))
