import OMAStatements.S_mo_340089
import Mathlib

/-!
Take f := sum of (c i)⁻¹ • b.coord i, where c i are the coordinates of p. Then f (b i) = (c i)⁻¹,
which gives the normalisation, uniqueness (agreement on a basis) and the kernel statement.
The conic evaluated on b i is the product of the two other coordinates, i.e. (c 0 c 1 c 2) (c i)⁻¹.
Scaling p by a scales the conic by a ^ 2, which does not change the kernel.
-/

theorem OMA.solution : type_of% @OMA.S_mo_340089.main := by
  intro K V _ _ _ b p hp
  let f : V →ₗ[K] K := ∑ i, (b.coord i p)⁻¹ • b.coord i
  have hf : ∀ i, f (b i) = (b.coord i p)⁻¹ := by
    intro i
    simp [f, Finsupp.single_apply]
  have h1 : ∀ i, f ((b.coord i p) • b i) = 1 := by
    intro i
    rw [map_smul, hf, smul_eq_mul, mul_inv_cancel₀ (hp i)]
  have hconic : OMA.S_mo_340089.conic b p = (b.coord 0 p * b.coord 1 p * b.coord 2 p) • f := by
    refine b.ext fun i => ?_
    rw [LinearMap.smul_apply, hf, smul_eq_mul]
    have h0 : b.repr p 0 ≠ 0 := hp 0
    have h1' : b.repr p 1 ≠ 0 := hp 1
    have h2 : b.repr p 2 ≠ 0 := hp 2
    fin_cases i
    · simp [OMA.S_mo_340089.conic]
      linear_combination (-(b.repr p 1 * b.repr p 2)) * mul_inv_cancel₀ h0
    · simp [OMA.S_mo_340089.conic]
      linear_combination (-(b.repr p 2 * b.repr p 0)) * mul_inv_cancel₀ h1'
    · simp [OMA.S_mo_340089.conic]
      linear_combination (-(b.repr p 0 * b.repr p 1)) * mul_inv_cancel₀ h2
  have hsc : ∀ a : K, OMA.S_mo_340089.conic b (a • p) = (a ^ 2) • OMA.S_mo_340089.conic b p := by
    intro a
    apply LinearMap.ext
    intro v
    simp only [OMA.S_mo_340089.conic, map_smul, smul_eq_mul, LinearMap.add_apply,
      LinearMap.smul_apply]
    ring
  refine ⟨f, h1, ?_, ?_, hconic, ?_⟩
  · intro g hg
    refine b.ext fun i => ?_
    have := hg i
    rw [map_smul, smul_eq_mul] at this
    rw [hf]
    exact eq_inv_of_mul_eq_one_right this
  · intro i j
    rw [LinearMap.mem_ker, map_sub, h1, h1, sub_self]
  · intro a ha
    rw [hsc, hconic, smul_smul]
    exact LinearMap.ker_smul f _ (mul_ne_zero (pow_ne_zero 2 ha)
      (mul_ne_zero (mul_ne_zero (hp 0) (hp 1)) (hp 2)))
