import OMAStatements.S_mo_283945
import Mathlib

/-!
Part 1: the roots of the product are the values `a i * z + b i`; match each root with the one of the
same index, which moves by `‖a i‖ * dist z w`.
Part 2: match a root of `P z` with a root of `P 0` to get inward motion for large `‖z‖`, and iterate a
choice of matched roots near a fixed point `w` to get a sequence converging geometrically to `w`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_283945.main := by
  refine ⟨?_, ?_⟩
  · intro ι _ a b K ha z w
    have hroots : ∀ g : ι → ℂ,
        (∏ i, (Polynomial.X - Polynomial.C (g i))).roots = Finset.univ.val.map g := by
      intro g
      have : (∏ i, (Polynomial.X - Polynomial.C (g i)))
          = ((Finset.univ.val.map g).map fun c => Polynomial.X - Polynomial.C c).prod := by
        rw [Multiset.map_map]
        rfl
      rw [this, Polynomial.roots_multiset_prod_X_sub_C]
    show Multiset.Rel _ _ _
    rw [hroots, hroots, Multiset.rel_map]
    apply Multiset.rel_refl_of_refl_on
    intro i _
    rw [dist_eq_norm, dist_eq_norm]
    have : a i * z + b i - (a i * w + b i) = a i * (z - w) := by ring
    rw [this, norm_mul]
    exact mul_le_mul_of_nonneg_right (ha i) (norm_nonneg _)
  · intro P K hK0 hK1 hP hRC
    refine ⟨?_, ?_⟩
    · set M : ℝ := ∑ v ∈ (P 0).roots.toFinset, ‖v‖ with hM
      have hMb : ∀ v ∈ (P 0).roots, ‖v‖ ≤ M := fun v hv =>
        Finset.single_le_sum (f := fun v => ‖v‖) (fun _ _ => norm_nonneg _)
          (Multiset.mem_toFinset.2 hv)
      refine ⟨M / (1 - K), ?_⟩
      intro z hz u hu
      obtain ⟨v, hv, huv⟩ := Multiset.exists_mem_of_rel_of_mem (hRC z 0) hu
      rw [dist_zero_right] at huv
      have h1 : ‖u‖ ≤ ‖v‖ + dist u v := by
        rw [dist_eq_norm]
        calc ‖u‖ = ‖v + (u - v)‖ := by rw [add_sub_cancel]
          _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le _ _
      have hK : 0 < 1 - K := by linarith
      rw [div_lt_iff₀ hK] at hz
      have := hMb v hv
      nlinarith
    · intro w hw z
      have hwr : w ∈ (P w).roots := (Polynomial.mem_roots (hP w)).2 hw
      have hex : ∀ y : ℂ, ∃ v ∈ (P y).roots, dist w v ≤ K * dist w y :=
        fun y => Multiset.exists_mem_of_rel_of_mem (hRC w y) hwr
      choose f hf1 hf2 using hex
      refine ⟨fun n => f^[n] z, rfl, ?_, ?_⟩
      · intro n
        show f^[n + 1] z ∈ _
        rw [Function.iterate_succ_apply']
        exact hf1 _
      · have hb : ∀ n : ℕ, dist w (f^[n] z) ≤ K ^ n * dist w z := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [Function.iterate_succ_apply', pow_succ]
            calc dist w (f (f^[n] z)) ≤ K * dist w (f^[n] z) := hf2 _
              _ ≤ K * (K ^ n * dist w z) := mul_le_mul_of_nonneg_left ih hK0
              _ = K ^ n * K * dist w z := by ring
        rw [tendsto_iff_dist_tendsto_zero]
        have hlim : Filter.Tendsto (fun n : ℕ => K ^ n * dist w z) Filter.atTop (nhds 0) := by
          have := (tendsto_pow_atTop_nhds_zero_of_lt_one hK0 hK1).mul_const (dist w z)
          rwa [zero_mul] at this
        refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hlim
        rw [dist_comm]
        exact hb n
