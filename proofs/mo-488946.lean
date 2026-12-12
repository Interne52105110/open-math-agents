import OMAStatements.S_mo_488946
import Mathlib

/-!
Conjugation by the shift and its inverse generates every family member. The two inclusions then generate both factors.
-/

open SemidirectProduct in
theorem OMA.solution : type_of% @OMA.S_mo_488946.main := by
  intro N _ x hx φ hs
  let t := Multiplicative.ofAdd (1 : ℤ)
  let H : Subgroup (N ⋊[φ] Multiplicative ℤ) := Subgroup.closure {inl (x 0), inr t}
  have ht : inr t ∈ H := Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)
  have hti : inr t⁻¹ ∈ H := by rw [map_inv]; exact H.inv_mem ht
  have hl : ∀ n, inl (x n) ∈ H := by
    intro n
    induction n using Int.induction_on with
    | zero => exact Subgroup.subset_closure (Set.mem_insert _ _)
    | succ n ih =>
      rw [← hs, inl_aut]
      exact H.mul_mem (H.mul_mem ht ih) hti
    | pred n ih =>
      have he : (φ t)⁻¹ (x (-(n : ℤ))) = x (-(n : ℤ) - 1) := by
        have hh : φ t (x (-(n : ℤ) - 1)) = x (-(n : ℤ)) := by
          rw [show t = Multiplicative.ofAdd (1 : ℤ) from rfl, hs, sub_add_cancel]
        rw [← hh]
        exact (φ t).symm_apply_apply _
      rw [← he, inl_aut_inv]
      exact H.mul_mem (H.mul_mem hti ih) ht
  have hn : ⊤ ≤ H.comap inl := by
    rw [← hx, Subgroup.closure_le]
    rintro _ ⟨n, rfl⟩
    exact hl n
  apply top_unique
  intro z _
  change z ∈ H
  rw [← inl_left_mul_inr_right z]
  apply H.mul_mem (hn (show z.left ∈ (⊤ : Subgroup N) from trivial))
  have hr := H.zpow_mem ht z.right.toAdd
  rw [← map_zpow, show t ^ z.right.toAdd = z.right by
    change Multiplicative.ofAdd (1 : ℤ) ^ z.right.toAdd = z.right
    rw [← Int.ofAdd_mul, one_mul]; rfl] at hr
  exact hr
