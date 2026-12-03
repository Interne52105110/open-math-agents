import OMAStatements.S_mo_222671
import Mathlib

/-!
The statement is false. Take k = L = ℂ with the commutator bracket, which is zero. Every
alternating bilinear form on the one-dimensional space ℂ vanishes (b x y = x * y * b 1 1 = 0),
so the cohomology hypothesis holds with f = 0. But ℂ is a nonzero abelian Lie algebra, and an
abelian semisimple Lie algebra (it has trivial radical) is trivial.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_222671.main) := by
  intro hmain
  let _ : LieRing ℂ := LieRing.ofAssociativeRing
  have hcoh : OMA.S_mo_222671.secondCohomologyVanishes ℂ ℂ := by
    intro b hb _
    refine ⟨0, fun x y => ?_⟩
    rw [LinearMap.zero_apply]
    have h1 : b x y = b (x • 1) (y • 1) := by
      rw [smul_eq_mul, smul_eq_mul, mul_one, mul_one]
    rw [h1]
    simp only [map_smul, LinearMap.smul_apply, hb, smul_zero]
  have hsemi : LieAlgebra.IsSemisimple ℂ ℂ := hmain ℂ ℂ hcoh
  have hsub : Subsingleton ℂ :=
    LieAlgebra.subsingleton_of_hasTrivialRadical_lie_abelian ℂ ℂ
      (h := ⟨fun x y => (sub_eq_zero.mpr (mul_comm x y) : x * y - y * x = 0)⟩)
  exact zero_ne_one (Subsingleton.elim (0 : ℂ) 1)
