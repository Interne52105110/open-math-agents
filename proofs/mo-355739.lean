import OMAStatements.S_mo_355739
import Mathlib

/-!
The lower bound makes the kernel trivial. Put x equal to the inverse applied to y.
Expand the quadratic form at x minus λy and the squared norm at y minus λx.
-/

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_355739.main := by
  intro n A l hl hA h
  have nn (v : Fin n → ℝ) : 0 ≤ dotProduct v v :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have pos (v : Fin n → ℝ) := (mul_nonneg hl.le (nn v)).trans (h v).1
  have hu : IsUnit A.det := by
    apply (A.isUnit_iff_isUnit_det).mp
    apply mulVec_injective_iff_isUnit.mp
    intro x y he
    have e := (h (x - y)).1
    rw [mulVec_sub, he, sub_self, dotProduct_zero] at e
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    exact le_antisymm (nonpos_of_mul_nonpos_right e hl) (nn _)
  refine ⟨hu, by rw [transpose_nonsing_inv, hA], ?_⟩
  intro y
  let x := A⁻¹.mulVec y
  have he : A.mulVec x = y := by
    unfold x
    rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have sym := dotProduct_transpose_mulVec A y x
  rw [hA, he] at sym
  have hxy := dotProduct_comm x y
  constructor
  · have e := pos (x - l • y)
    rw [mulVec_sub, he, mulVec_smul] at e
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul] at e
    have b := (h y).2
    rw [← div_eq_inv_mul, le_div_iff₀ hl] at b
    change l * dotProduct y y ≤ dotProduct y x
    linarith only [e, mul_le_mul_of_nonneg_left b hl.le, sym, hxy,
      congrArg (fun z : ℝ => l * z) sym]
  · have b := (h x).1
    rw [he] at b
    have e := nn (y - l • x)
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
      smul_eq_mul] at e
    rw [← div_eq_inv_mul, le_div_iff₀ hl]
    change dotProduct y x * l ≤ dotProduct y y
    linarith only [e, mul_le_mul_of_nonneg_left b hl.le]
