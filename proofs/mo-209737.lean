import OMAStatements.S_mo_209737
import Mathlib

/-!
Part 1 is formal: `pair (L u) ρ = pair u (L* ρ) = 0`, solutions differ by an element of
`ker L = F · one`, and subtracting `pair u ρ • one` centres a solution.
Part 2: let `φ f = ∑ f i * ρ i`.  The range of `A` lies in `ker φ` (adjointness), and both
have dimension `n - 1` by rank-nullity (`ker A` is the line of constants, `φ` is onto), so
they are equal; this gives the solvability criterion, the centred solution, and, testing a
vector `ψ` of `ker Aᵀ` against `e_i - ρ i • 1 ∈ ker φ = range A`, that `ψ = (∑ ψ) • ρ`.
Part 3 is an explicit computation with the rows of the matrix.
-/

open OMA.S_mo_209737 in
theorem OMA.solution : type_of% @OMA.S_mo_209737.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro F V _ _ _ E ρ hρ h1
    have p0 : ∀ u, E.pair u 0 = 0 := by
      intro u
      have h := E.pair_smul_right 0 u 0
      rw [zero_smul, zero_mul] at h
      exact h
    have hB : ∀ u₁ u₂, E.L u₁ = E.L u₂ ↔ ∃ c : F, u₁ = u₂ + c • E.one := by
      intro u₁ u₂
      constructor
      · intro h
        have h0 : E.L (u₁ - u₂) = 0 := by rw [map_sub, h, sub_self]
        obtain ⟨c, hc⟩ := (E.ker_L _).1 h0
        exact ⟨c, eq_add_of_sub_eq' hc⟩
      · rintro ⟨c, rfl⟩
        rw [map_add, (E.ker_L _).2 ⟨c, rfl⟩, add_zero]
    refine ⟨?_, hB, ?_, ?_⟩
    · rintro f ⟨u, rfl⟩
      rw [E.adjoint, hρ, p0]
    · rintro f ⟨u, rfl⟩
      refine ⟨u - E.pair u ρ • E.one, ⟨?_, ?_⟩, ?_⟩
      · rw [map_sub, (E.ker_L _).2 ⟨_, rfl⟩, sub_zero]
      · rw [sub_eq_add_neg, ← neg_smul, E.pair_add_left, E.pair_smul_left, h1]
        ring
      · rintro w ⟨hw1, hw2⟩
        obtain ⟨c, hc⟩ := (hB w u).1 hw1
        have hc2 : c = -E.pair u ρ := by
          have h := hw2
          rw [hc, E.pair_add_left, E.pair_smul_left, h1, mul_one] at h
          linear_combination h
        rw [hc, hc2, neg_smul, sub_eq_add_neg]
    · rintro h f ⟨u, rfl⟩
      rw [E.adjoint, h, p0]
  · intro F _ n A ρ hker hρ hsum
    obtain ⟨φ, hφ⟩ : ∃ φ : (Fin n → F) →ₗ[F] F, ∀ f, φ f = ∑ i, f i * ρ i :=
      ⟨{ toFun := fun f => ∑ i, f i * ρ i
         map_add' := fun f g => by
           show ∑ i, (f i + g i) * ρ i = ∑ i, f i * ρ i + ∑ i, g i * ρ i
           rw [← Finset.sum_add_distrib]
           exact Finset.sum_congr rfl (fun i _ => add_mul _ _ _)
         map_smul' := fun c f => by
           show ∑ i, (c * f i) * ρ i = c * ∑ i, f i * ρ i
           rw [Finset.mul_sum]
           exact Finset.sum_congr rfl (fun i _ => mul_assoc _ _ _) }, fun f => rfl⟩
    have h1 : φ (fun _ => (1 : F)) = 1 :=
      (hφ _).trans (by
        simp only [one_mul]
        exact hsum)
    have hsing : ∀ (v : Fin n → F) (i : Fin n),
        ∑ j, (Pi.single i (1 : F) : Fin n → F) j * v j = v i := by
      intro v i
      rw [Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, one_mul]
      · intro j _ hj
        rw [Pi.single_eq_of_ne hj, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ i) h
    have adj : ∀ (ψ u : Fin n → F), A.transpose.mulVec ψ = 0 →
        ∑ i, A.mulVec u i * ψ i = 0 := by
      intro ψ u h
      have e : ∑ i, A.mulVec u i * ψ i = dotProduct (A.mulVec u) ψ := rfl
      rw [e, dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h,
        zero_dotProduct]
    have hone : (fun _ => (1 : F) : Fin n → F) ≠ 0 := by
      intro h
      have h2 := h1
      rw [h, map_zero] at h2
      exact zero_ne_one h2
    have hk : LinearMap.ker A.mulVecLin = Submodule.span F {(fun _ => (1 : F) : Fin n → F)} := by
      ext u
      rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro h
        obtain ⟨c, hc⟩ := (hker u).1 h
        exact ⟨c, hc.symm ▸ funext fun i => mul_one c⟩
      · rintro ⟨c, rfl⟩
        exact (hker _).2 ⟨c, funext fun i => mul_one c⟩
    have hrangeker : LinearMap.range A.mulVecLin = LinearMap.ker φ := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rintro _ ⟨u, rfl⟩
        rw [LinearMap.mem_ker]
        exact (hφ _).trans (adj ρ u hρ)
      · have r1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
        have r2 := LinearMap.finrank_range_add_finrank_ker φ
        have k1 : Module.finrank F (LinearMap.ker A.mulVecLin) = 1 := by
          rw [hk]
          exact finrank_span_singleton hone
        have k2 : Module.finrank F (LinearMap.range φ) = 1 := by
          have hs : LinearMap.range φ = ⊤ := by
            rw [LinearMap.range_eq_top]
            intro c
            exact ⟨c • fun _ => (1 : F), by rw [map_smul, h1, smul_eq_mul, mul_one]⟩
          rw [hs, finrank_top, Module.finrank_self]
        omega
    have hb : ∀ f : Fin n → F, (∃ u, A.mulVec u = f) ↔ ∑ i, f i * ρ i = 0 := by
      intro f
      constructor
      · rintro ⟨u, rfl⟩
        exact adj ρ u hρ
      · intro hf
        have hm : f ∈ LinearMap.ker φ := LinearMap.mem_ker.2 ((hφ f).trans hf)
        rw [← hrangeker] at hm
        obtain ⟨u, hu⟩ := LinearMap.mem_range.1 hm
        exact ⟨u, hu⟩
    refine ⟨?_, hb, ?_⟩
    · intro ψ
      constructor
      · intro hψ
        refine ⟨∑ j, ψ j, ?_⟩
        funext i
        have hφi : φ (Pi.single i 1) = ρ i := (hφ _).trans (hsing ρ i)
        have hg : φ (Pi.single i 1 - φ (Pi.single i 1) • fun _ => (1 : F)) = 0 := by
          rw [map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_self]
        have hm : (Pi.single i 1 - φ (Pi.single i 1) • fun _ => (1 : F)) ∈
            LinearMap.range A.mulVecLin := by
          rw [hrangeker]
          exact LinearMap.mem_ker.2 hg
        obtain ⟨u, hu⟩ := LinearMap.mem_range.1 hm
        have hu' : A.mulVec u = Pi.single i 1 - φ (Pi.single i 1) • fun _ => (1 : F) := hu
        have h3 := adj ψ u hψ
        rw [hu'] at h3
        have h4 : ∑ j, (Pi.single i (1 : F) - φ (Pi.single i 1) • fun _ => (1 : F) :
            Fin n → F) j * ψ j = ψ i - ρ i * ∑ j, ψ j := by
          calc ∑ j, (Pi.single i (1 : F) - φ (Pi.single i 1) • fun _ => (1 : F) :
              Fin n → F) j * ψ j
              = ∑ j, ((Pi.single i (1 : F) : Fin n → F) j * ψ j - ρ i * ψ j) :=
                Finset.sum_congr rfl (fun j _ => by
                  rw [hφi]
                  show ((Pi.single i (1 : F) : Fin n → F) j - ρ i * 1) * ψ j = _
                  ring)
            _ = ψ i - ρ i * ∑ j, ψ j := by
                rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsing]
        show ψ i = (∑ j, ψ j) * ρ i
        linear_combination h4.symm.trans h3
      · rintro ⟨c, rfl⟩
        rw [Matrix.mulVec_smul, hρ, smul_zero]
    · intro f hf
      obtain ⟨u, hu⟩ := (hb f).2 hf
      refine ⟨u - φ u • fun _ => (1 : F), ⟨?_, ?_⟩, ?_⟩
      · rw [Matrix.mulVec_sub, Matrix.mulVec_smul, (hker _).2 ⟨1, rfl⟩, smul_zero, sub_zero]
        exact hu
      · have e : φ (u - φ u • fun _ => (1 : F)) = 0 := by
          rw [map_sub, map_smul, h1, smul_eq_mul, mul_one, sub_self]
        exact (hφ _).symm.trans e
      · rintro w ⟨hw1, hw2⟩
        have h0 : A.mulVec (w - u) = 0 := by rw [Matrix.mulVec_sub, hw1, hu, sub_self]
        obtain ⟨c, hc⟩ := (hker _).1 h0
        have hc' : φ (w - u) = c := by
          have e : (fun _ => c : Fin n → F) = c • fun _ => (1 : F) :=
            funext fun i => (mul_one c).symm
          rw [hc, e, map_smul, h1, smul_eq_mul, mul_one]
        rw [map_sub, hφ w, hw2, zero_sub] at hc'
        have hw : w = u + fun _ => c := by
          rw [← hc]
          abel
        rw [hw, ← hc']
        funext i
        show u i + -φ u = u i - φ u * 1
        ring
  · have m0 : ∀ u : Fin 3 → ℚ,
        nonDivMatrix.mulVec u 0 = (-2) * u 0 + 1 * u 1 + 1 * u 2 := fun u => by
      show ∑ j, nonDivMatrix 0 j * u j = _
      rw [Fin.sum_univ_three]
      rfl
    have m1 : ∀ u : Fin 3 → ℚ,
        nonDivMatrix.mulVec u 1 = 1 * u 0 + (-2) * u 1 + 1 * u 2 := fun u => by
      show ∑ j, nonDivMatrix 1 j * u j = _
      rw [Fin.sum_univ_three]
      rfl
    have m2 : ∀ u : Fin 3 → ℚ,
        nonDivMatrix.mulVec u 2 = (1 : ℚ) / 2 * u 0 + (1 : ℚ) / 2 * u 1 + (-1) * u 2 :=
      fun u => by
      show ∑ j, nonDivMatrix 2 j * u j = _
      rw [Fin.sum_univ_three]
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u
      constructor
      · intro h
        have h0 : nonDivMatrix.mulVec u 0 = 0 := congrFun h 0
        have h1 : nonDivMatrix.mulVec u 1 = 0 := congrFun h 1
        rw [m0] at h0
        rw [m1] at h1
        refine ⟨u 0, ?_⟩
        funext i
        fin_cases i
        · rfl
        · show u 1 = u 0
          linarith
        · show u 2 = u 0
          linarith
      · rintro ⟨c, rfl⟩
        funext i
        fin_cases i
        · show nonDivMatrix.mulVec (fun _ => c) 0 = 0
          rw [m0]
          ring
        · show nonDivMatrix.mulVec (fun _ => c) 1 = 0
          rw [m1]
          ring
        · show nonDivMatrix.mulVec (fun _ => c) 2 = 0
          rw [m2]
          ring
    · funext i
      fin_cases i
      · show ∑ j, nonDivMatrix j 0 * nonDivDensity j = 0
        rw [Fin.sum_univ_three]
        show (-2) * ((1 : ℚ) / 4) + 1 * ((1 : ℚ) / 4) + (1 : ℚ) / 2 * ((1 : ℚ) / 2) = 0
        norm_num
      · show ∑ j, nonDivMatrix j 1 * nonDivDensity j = 0
        rw [Fin.sum_univ_three]
        show 1 * ((1 : ℚ) / 4) + (-2) * ((1 : ℚ) / 4) + (1 : ℚ) / 2 * ((1 : ℚ) / 2) = 0
        norm_num
      · show ∑ j, nonDivMatrix j 2 * nonDivDensity j = 0
        rw [Fin.sum_univ_three]
        show 1 * ((1 : ℚ) / 4) + 1 * ((1 : ℚ) / 4) + (-1) * ((1 : ℚ) / 2) = 0
        norm_num
    · intro i
      fin_cases i
      · show (0 : ℚ) < 1 / 4
        norm_num
      · show (0 : ℚ) < 1 / 4
        norm_num
      · show (0 : ℚ) < 1 / 2
        norm_num
    · rw [Fin.sum_univ_three]
      show (1 : ℚ) / 4 + (1 : ℚ) / 4 + (1 : ℚ) / 2 = 1
      norm_num
    · refine ⟨![1, 0, -1], ?_, ?_⟩
      · rw [Fin.sum_univ_three]
        show (1 : ℚ) + 0 + -1 = 0
        norm_num
      · rintro ⟨u, hu⟩
        have h0 : nonDivMatrix.mulVec u 0 = 1 := congrFun hu 0
        have h1 : nonDivMatrix.mulVec u 1 = 0 := congrFun hu 1
        have h2 : nonDivMatrix.mulVec u 2 = -1 := congrFun hu 2
        rw [m0] at h0
        rw [m1] at h1
        rw [m2] at h2
        linarith
    · refine ⟨nonDivMatrix.mulVec ![1, 0, 0], ?_, ![1, 0, 0], rfl⟩
      rw [Fin.sum_univ_three, m0, m1, m2]
      show ((-2) * 1 + 1 * 0 + 1 * 0 + (1 * 1 + (-2) * 0 + 1 * 0) +
        ((1 : ℚ) / 2 * 1 + (1 : ℚ) / 2 * 0 + (-1) * 0) : ℚ) ≠ 0
      norm_num
