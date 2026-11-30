import OMAStatements.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes

/-! The regular 5-simplex with vertices `6 e_i - (1, …, 1)`: coordinate sums vanish; coordinate `j`
of `∑ c_i • v_i` is `6 c_j - ∑ c_i`; two vertices differ by `6` in two coordinates; and the
transposition `(i j)` of the coordinates maps `v_j` to `v_i`. -/

open OMA.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes in
theorem OMA.solution : type_of% @OMA.S_wp_convex_uniform_5_polytopes_find_and_classify_the_complete_set_of_these_shapes.main := by
  refine ⟨fun i => ?_, fun c h1 h2 j => ?_, fun i j hij => ?_,
    fun i j => ⟨Equiv.swap i j, fun k => ?_⟩⟩
  · fin_cases i <;> simp [vertex, Fin.sum_univ_six] <;> norm_num
  · have hj := congrFun h2 j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_six] at h1 hj
    fin_cases j <;> simp [vertex] at hj ⊢ <;> linarith
  · fin_cases i <;> fin_cases j <;> simp_all [vertex, Fin.sum_univ_six] <;> norm_num
  · have key : (i = k) ↔ (j = Equiv.swap i j k) := by
      rw [eq_comm (a := j), Equiv.swap_apply_eq_iff, Equiv.swap_apply_right, eq_comm]
    simp [vertex, key]
