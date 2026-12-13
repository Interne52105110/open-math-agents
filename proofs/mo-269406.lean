import OMAStatements.S_mo_269406
import Mathlib

/-!
Apply the subadditive limit theorem on each cyclic semigroup. Compare limits for the triangle inequality and restrict to multiples for homogeneity.
-/

open Filter in
theorem OMA.solution : type_of% @OMA.S_mo_269406.main := by
  intro A _ l hn ht
  have sub (h : A) : Subadditive (fun n : ℕ => l (n • h)) := by
    intro m n
    simp only [add_smul]
    exact ht _ _
  have bd (h : A) : BddBelow (Set.range fun n : ℕ => l (n • h) / (n : ℝ)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact div_nonneg (hn _) (Nat.cast_nonneg _)
  let s := fun h => (sub h).lim
  have conv (h : A) : Tendsto (fun n : ℕ => l (n • h) / (n : ℝ)) atTop (nhds (s h)) :=
    (sub h).tendsto_lim (bd h)
  refine ⟨s, conv, ?_, ?_, ?_⟩
  · intro h
    exact ⟨ge_of_tendsto (conv h) (Eventually.of_forall fun _ =>
      div_nonneg (hn _) (Nat.cast_nonneg _)), by
        simpa [s] using (sub h).lim_le_div (bd h) (n := 1) one_ne_zero⟩
  · intro a b
    apply le_of_tendsto_of_tendsto (conv _) ((conv a).add (conv b))
    refine Eventually.of_forall fun n => ?_
    simp only [smul_add, ← add_div]
    exact div_le_div_of_nonneg_right (ht _ _) (Nat.cast_nonneg _)
  · intro k h
    by_cases hk : k = 0
    · simp only [hk, zero_smul, Nat.cast_zero, zero_mul]
      apply tendsto_nhds_unique (conv 0)
      simp only [smul_zero]
      exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hm : StrictMono (fun n : ℕ => n*k) := fun _ _ hab =>
      Nat.mul_lt_mul_of_pos_right hab (Nat.pos_of_ne_zero hk)
    apply tendsto_nhds_unique (conv _)
    apply (((conv h).comp hm.tendsto_atTop).const_mul (k : ℝ)).congr'
    filter_upwards [eventually_gt_atTop 0] with n hn'
    simp only [Function.comp_apply, Nat.cast_mul, mul_smul]
    field_simp
