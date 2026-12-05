import OMAStatements.S_mo_294648
import Mathlib

/-!
We take the dual of a polymatroid violating the Ingleton inequality: n is 4 on the whole set,
2 on triples, 1 on pairs except {0,1}, and 0 otherwise. Monotonicity and supermodularity are
finite checks. If V represented n, the sums P = V{1,3} + V{0,3} and Q = V{1,2} + V{0,2} would have
dimension 2 each, meet in V{0,1} = 0, so P + Q has dimension 4, while it lies in
V{1,2,3} + V{0,2,3}, of dimension 2 + 2 - 1 = 3.
-/

theorem OMA.solution : type_of% @OMA.S_mo_294648.main := by
  intro K _
  refine ⟨fun a => if a = Finset.univ then 4 else
    if a = {1,2,3} ∨ a = {0,2,3} ∨ a = {0,1,3} ∨ a = {0,1,2} then 2 else
    if a = {2,3} ∨ a = {1,3} ∨ a = {1,2} ∨ a = {0,3} ∨ a = {0,2} then 1 else 0, ?_, ?_, ?_⟩
  · intro a b
    revert a b
    decide +kernel
  · decide +kernel
  · intro E _ _
    rintro ⟨V, hfd, hrk, hinf⟩
    have mono : ∀ a b, a ≤ b → V a ≤ V b := fun a b h => by
      have h1 : V a = V a ⊓ V b := by rw [← hinf, inf_eq_left.2 h]
      rw [h1]
      exact inf_le_right
    have f13 := hfd {1,3}
    have f03 := hfd {0,3}
    have f12 := hfd {1,2}
    have f02 := hfd {0,2}
    have f123 := hfd {1,2,3}
    have f023 := hfd {0,2,3}
    have f013 := hfd {0,1,3}
    have f012 := hfd {0,1,2}
    have f01 := hfd {0,1}
    have e13 : Module.finrank K (V {1,3}) = 1 := by rw [hrk]; decide
    have e03 : Module.finrank K (V {0,3}) = 1 := by rw [hrk]; decide
    have e12 : Module.finrank K (V {1,2}) = 1 := by rw [hrk]; decide
    have e02 : Module.finrank K (V {0,2}) = 1 := by rw [hrk]; decide
    have e3 : Module.finrank K (V {3}) = 0 := by rw [hrk]; decide
    have e2 : Module.finrank K (V {2}) = 0 := by rw [hrk]; decide
    have e01 : Module.finrank K (V {0,1}) = 0 := by rw [hrk]; decide
    have e123 : Module.finrank K (V {1,2,3}) = 2 := by rw [hrk]; decide
    have e023 : Module.finrank K (V {0,2,3}) = 2 := by rw [hrk]; decide
    have e23 : Module.finrank K (V {2,3}) = 1 := by rw [hrk]; decide
    have i1 : V {1,3} ⊓ V {0,3} = V {3} := by
      rw [← hinf]
      congr 1
    have i2 : V {1,2} ⊓ V {0,2} = V {2} := by
      rw [← hinf]
      congr 1
    have i3 : V {0,1,3} ⊓ V {0,1,2} = V {0,1} := by
      rw [← hinf]
      congr 1
    have i4 : V {1,2,3} ⊓ V {0,2,3} = V {2,3} := by
      rw [← hinf]
      congr 1
    have d1 := Submodule.finrank_sup_add_finrank_inf_eq (V {1,3}) (V {0,3})
    have d2 := Submodule.finrank_sup_add_finrank_inf_eq (V {1,2}) (V {0,2})
    have d4 := Submodule.finrank_sup_add_finrank_inf_eq (V {1,2,3}) (V {0,2,3})
    rw [i1, e3, e13, e03] at d1
    rw [i2, e2, e12, e02] at d2
    rw [i4, e23, e123, e023] at d4
    have hP : V {1,3} ⊔ V {0,3} ≤ V {0,1,3} :=
      sup_le (mono _ _ (by decide)) (mono _ _ (by decide))
    have hQ : V {1,2} ⊔ V {0,2} ≤ V {0,1,2} :=
      sup_le (mono _ _ (by decide)) (mono _ _ (by decide))
    have hPQ : (V {1,3} ⊔ V {0,3}) ⊓ (V {1,2} ⊔ V {0,2}) ≤ V {0,1} := by
      rw [← i3]
      exact inf_le_inf hP hQ
    have z := Submodule.finrank_mono hPQ
    have d3 := Submodule.finrank_sup_add_finrank_inf_eq (V {1,3} ⊔ V {0,3}) (V {1,2} ⊔ V {0,2})
    have hS : (V {1,3} ⊔ V {0,3}) ⊔ (V {1,2} ⊔ V {0,2}) ≤ V {1,2,3} ⊔ V {0,2,3} :=
      sup_le (sup_le (le_sup_of_le_left (mono _ _ (by decide)))
          (le_sup_of_le_right (mono _ _ (by decide))))
        (sup_le (le_sup_of_le_left (mono _ _ (by decide)))
          (le_sup_of_le_right (mono _ _ (by decide))))
    have w := Submodule.finrank_mono hS
    omega
