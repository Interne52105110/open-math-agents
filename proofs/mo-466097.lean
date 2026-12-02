import OMAStatements.S_mo_466097
import Mathlib

/-!
If `d` pairs to zero with every row of the family, it pairs to zero with their span, so a row
pairing to one is outside the span. Conversely, a vector outside a subspace of a vector space is
separated from it by a linear functional, every linear functional on a finite coordinate space is
a pairing with some vector `d`, and a nonzero element of the field with two elements is one.
-/

theorem OMA.solution : type_of% @OMA.S_mo_466097.main := by
  intro p q m a b
  constructor
  · rintro ⟨c, d, h0, h1⟩
    refine ⟨c, fun hmem => ?_⟩
    have hz : ∑ j, OMA.S_mo_466097.row b c j * d j = 0 := by
      refine Submodule.span_induction
        (p := fun (v : Fin q → ZMod 2) _ => ∑ j, v j * d j = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨k, rfl⟩
        exact h0 k
      · exact Finset.sum_eq_zero fun j _ => by rw [Pi.zero_apply, zero_mul]
      · intro x y _ _ hx hy
        have hx' : ∑ j, x j * d j = 0 := hx
        have hy' : ∑ j, y j * d j = 0 := hy
        have e : ∑ j, (x + y) j * d j = ∑ j, x j * d j + ∑ j, y j * d j := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => by rw [Pi.add_apply, add_mul]
        show ∑ j, (x + y) j * d j = 0
        rw [e, hx', hy', add_zero]
      · intro r x _ hx
        have hx' : ∑ j, x j * d j = 0 := hx
        have e : ∑ j, (r • x) j * d j = r * ∑ j, x j * d j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
        show ∑ j, (r • x) j * d j = 0
        rw [e, hx', mul_zero]
    rw [hz] at h1
    exact zero_ne_one h1
  · rintro ⟨c, hc⟩
    obtain ⟨f, hf, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hc inferInstance
    have key : ∀ v : Fin q → ZMod 2, f v = ∑ j, v j * f (Pi.single j 1) := by
      intro v
      have h1 := congrArg f (pi_eq_sum_univ' v)
      rw [map_sum] at h1
      rw [h1]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
    have h01 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    have hb1 : f (OMA.S_mo_466097.row b c) = 1 := h01 _ hf
    have hk0 : ∀ k, f (OMA.S_mo_466097.row (a k) c) = 0 := by
      intro k
      have hmem : f (OMA.S_mo_466097.row (a k) c) ∈ Submodule.map f
          (Submodule.span (ZMod 2) (Set.range fun k => OMA.S_mo_466097.row (a k) c)) :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨k, rfl⟩)
      rw [hmap] at hmem
      exact (Submodule.mem_bot _).mp hmem
    exact ⟨c, fun j => f (Pi.single j 1), fun k => (key _).symm.trans (hk0 k),
      (key _).symm.trans hb1⟩
