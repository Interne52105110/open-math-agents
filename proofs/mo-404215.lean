import OMAStatements.S_mo_404215
import Mathlib

/-!
Conjugation on the normal subgroup induces a homomorphism to outer automorphisms killing the subgroup. Apply the index two multiplication criterion.
-/

open OMA.S_mo_404215 in
theorem OMA.solution : type_of% @OMA.S_mo_404215.main := by
  intro G _ N _ h
  have normal : (innSubgroup N).Normal := by
    constructor
    rintro a ⟨n,rfl⟩ b
    refine ⟨b n, ?_⟩
    apply MulEquiv.ext
    intro x
    change b n * x * (b n)⁻¹ = b (n * b.symm x * n⁻¹)
    simp
  refine ⟨normal, ?_⟩
  let f : G →* MulAut N :=
    { toFun := conjOn N
      map_one' := by
        apply MulEquiv.ext
        intro x
        apply Subtype.ext
        change 1 * x.val * (1 : G)⁻¹ = x.val
        simp
      map_mul' := by
        intro a b
        apply MulEquiv.ext
        intro x
        apply Subtype.ext
        change a * b * x.val * (a * b)⁻¹ = a * (b * x.val * b⁻¹) * a⁻¹
        simp [mul_assoc] }
  let q := (QuotientGroup.mk' (innSubgroup N)).comp f
  have kill : ∀ a ∈ N, q a = 1 := by
    intro a ha
    exact (QuotientGroup.eq_one_iff (f a)).mpr ⟨⟨a,ha⟩,rfl⟩
  intro a b ha hb
  have hs := Subgroup.sq_mem_of_index_two h a
  have hm : a⁻¹ * b ∈ N := (Subgroup.mul_mem_iff_of_index_two h).mpr (by simp [ha,hb])
  refine ⟨hs,hm,?_,?_⟩
  · change q a = q b
    have he := kill _ hm
    rw [map_mul, map_inv, inv_mul_eq_one] at he
    exact he
  · change q a ^ 2 = 1
    rw [← map_pow]
    exact kill _ hs
