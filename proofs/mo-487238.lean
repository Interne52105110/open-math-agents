import OMAStatements.S_mo_487238
import Mathlib

/-!
Forward: a nonzero functional on `V ⧸ p` is nonzero on the image of some basis vector `b j`,
which is then not in `p`, so `a j k > 0`; evaluating the identity at `b j` gives
`μ H = -evalRoot (a j) H`. Backward: the coordinate functional `b.coord i` vanishes on `p`
(every spanning vector has index different from `i`), so it descends to the quotient, is
nonzero there, and the identity holds on every basis vector, hence everywhere.
-/

theorem OMA.solution : type_of% @OMA.S_mo_487238.main := by
  classical
  intro n k I V _ _ b a D hD p hp μ
  constructor
  · rintro ⟨f, hf0, hf⟩
    have hex : ∃ j, f (p.mkQ (b j)) ≠ 0 := by
      by_contra h
      rw [not_exists] at h
      apply hf0
      apply Submodule.linearMap_qext
      refine b.ext fun j => ?_
      show f (p.mkQ (b j)) = (0 : (V ⧸ p) →ₗ[ℂ] ℂ) (p.mkQ (b j))
      rw [LinearMap.zero_apply]
      exact not_not.1 (h j)
    obtain ⟨j, hj⟩ := hex
    have hpos : 0 < a j k := by
      by_contra hneg
      rw [not_lt] at hneg
      apply hj
      have hmem : b j ∈ p := by
        rw [hp]
        exact Submodule.subset_span ⟨j, hneg, rfl⟩
      have h0 : p.mkQ (b j) = 0 := (Submodule.Quotient.mk_eq_zero p).2 hmem
      rw [h0, map_zero]
    refine ⟨j, hpos, fun H => ?_⟩
    have := hf H (b j)
    rw [hD, map_smul, map_smul, smul_eq_mul] at this
    have h2 : (μ H + OMA.S_mo_487238.evalRoot (a j) H) * f (p.mkQ (b j)) = 0 := by
      linear_combination -this
    rcases mul_eq_zero.1 h2 with h | h
    · linear_combination h
    · exact absurd h hj
  · rintro ⟨i, hi, hμ⟩
    have hle : p ≤ LinearMap.ker (b.coord i) := by
      rw [hp, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hji : j ≠ i := by
        rintro rfl
        exact (not_le.2 hi) hj
      rw [SetLike.mem_coe, LinearMap.mem_ker, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_apply, if_neg hji]
    refine ⟨p.liftQ (b.coord i) hle, ?_, ?_⟩
    · intro h0
      have := LinearMap.congr_fun h0 (p.mkQ (b i))
      rw [Submodule.mkQ_apply, Submodule.liftQ_apply, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_eq_same, LinearMap.zero_apply] at this
      exact one_ne_zero this
    · intro H x
      have key : -((p.liftQ (b.coord i) hle).comp (p.mkQ.comp (D H))) =
          (μ H) • ((p.liftQ (b.coord i) hle).comp p.mkQ) := by
        refine b.ext fun j => ?_
        show -(b.coord i (D H (b j))) = μ H * b.coord i (b j)
        rw [hD, map_smul, smul_eq_mul, hμ, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply]
        split_ifs with h
        · subst h
          ring
        · ring
      exact LinearMap.congr_fun key x
