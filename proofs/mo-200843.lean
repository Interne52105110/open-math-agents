import OMAStatements.S_mo_200843
import Mathlib

/-!
For `m : ℕ` let `Q m` be the ideal of series with zero constant term whose linear coefficients
at the variables `X i` with `(Nat.unpair i).1 < m` are nonzero only for finitely many `i`.
This is an ideal (the linear coefficient of `g * f` is `g(0)` times that of `f` when `f(0) = 0`),
it contains every variable, and `Q (m+1) ≤ Q m`. The series `F m` = sum of the `X (Nat.pair m n)`
lies in `Q m` but not in `Q (m+1)`. Hence the images of the `Q m` give a strictly decreasing chain
of submodules of the image of the maximal ideal in the quotient, which is not Artinian.
-/

open MvPowerSeries OMA.S_mo_200843 in
theorem OMA.solution : type_of% @OMA.S_mo_200843.main := by
  intro k _
  show ¬ IsArtinian (MvPowerSeries ℕ k ⧸ variableIdeal k)
    ↥(Ideal.map (Ideal.Quotient.mk (variableIdeal k))
      (RingHom.ker (constantCoeff : MvPowerSeries ℕ k →+* k)))
  intro hArt
  have hlin : ∀ (i : ℕ) (g f : MvPowerSeries ℕ k), constantCoeff f = 0 →
      coeff (Finsupp.single i 1) (g * f) = constantCoeff g * coeff (Finsupp.single i 1) f := by
    intro i g f hf
    rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map]
    simp [Finset.Nat.sum_antidiagonal_succ, coeff_zero_eq_constantCoeff_apply, hf]
  let Q : ℕ → Ideal (MvPowerSeries ℕ k) := fun m =>
    { carrier := {f | constantCoeff f = 0 ∧
        {i : ℕ | (Nat.unpair i).1 < m ∧ coeff (Finsupp.single i 1) f ≠ 0}.Finite}
      zero_mem' := by simp
      add_mem' := by
        rintro a b ⟨ha0, ha⟩ ⟨hb0, hb⟩
        refine ⟨by rw [map_add, ha0, hb0, add_zero], (ha.union hb).subset ?_⟩
        rintro i ⟨hi, hne⟩
        rw [map_add] at hne
        by_cases h : coeff (Finsupp.single i 1) a = 0
        · rw [h, zero_add] at hne
          exact Or.inr ⟨hi, hne⟩
        · exact Or.inl ⟨hi, h⟩
      smul_mem' := by
        rintro c f ⟨hf0, hf⟩
        refine ⟨?_, hf.subset ?_⟩
        · rw [smul_eq_mul, map_mul, hf0, mul_zero]
        · rintro i ⟨hi, hne⟩
          rw [smul_eq_mul, hlin i c f hf0] at hne
          exact ⟨hi, right_ne_zero_of_mul hne⟩ }
  have hmemQ : ∀ m f, f ∈ Q m ↔ (constantCoeff f = 0 ∧
      {i : ℕ | (Nat.unpair i).1 < m ∧ coeff (Finsupp.single i 1) f ≠ 0}.Finite) :=
    fun _ _ => Iff.rfl
  have hIQ : ∀ m, variableIdeal k ≤ Q m := by
    intro m
    show Ideal.span (Set.range (X : ℕ → MvPowerSeries ℕ k)) ≤ Q m
    apply Ideal.span_le.mpr
    rintro _ ⟨j, rfl⟩
    refine (hmemQ m (X j)).mpr ⟨constantCoeff_X j, (Set.finite_singleton j).subset ?_⟩
    rintro i ⟨_, hne⟩
    rw [coeff_X] at hne
    rw [Set.mem_singleton_iff]
    by_contra hij
    exact hne (if_neg (fun h => hij ((Finsupp.single_left_inj one_ne_zero).mp h)))
  have hanti : ∀ m, Q (m + 1) ≤ Q m := by
    intro m f hf
    obtain ⟨h0, h1⟩ := (hmemQ _ f).mp hf
    refine (hmemQ m f).mpr ⟨h0, h1.subset ?_⟩
    rintro i ⟨hi, hne⟩
    exact ⟨by omega, hne⟩
  let S : ℕ → Set (ℕ →₀ ℕ) := fun m => {s | ∃ n, s = Finsupp.single (Nat.pair m n) 1}
  let F : ℕ → MvPowerSeries ℕ k := fun m => Set.indicator (S m) (fun _ => (1 : k))
  have hF1 : ∀ m n, coeff (Finsupp.single (Nat.pair m n) 1) (F m) = 1 := by
    intro m n
    rw [coeff_apply]
    exact Set.indicator_of_mem (show Finsupp.single (Nat.pair m n) 1 ∈ S m from ⟨n, rfl⟩) _
  have hF0 : ∀ m s, s ∉ S m → coeff s (F m) = 0 := by
    intro m s hs
    rw [coeff_apply]
    exact Set.indicator_of_notMem hs _
  have hFconst : ∀ m, constantCoeff (F m) = 0 := by
    intro m
    rw [← coeff_zero_eq_constantCoeff_apply]
    apply hF0
    rintro ⟨n, hn⟩
    exact Finsupp.single_ne_zero.mpr one_ne_zero hn.symm
  have hlinF : ∀ m i, coeff (Finsupp.single i 1) (F m) ≠ 0 → (Nat.unpair i).1 = m := by
    intro m i h
    by_contra hne
    apply h
    apply hF0
    rintro ⟨n, hn⟩
    rw [Finsupp.single_left_inj one_ne_zero] at hn
    rw [hn, Nat.unpair_pair] at hne
    exact hne rfl
  have hFQ : ∀ m, F m ∈ Q m := by
    intro m
    refine (hmemQ _ _).mpr ⟨hFconst m, Set.finite_empty.subset ?_⟩
    rintro i ⟨hi, hne⟩
    have h2 := hlinF m i hne
    omega
  have hFQ' : ∀ m, F m ∉ Q (m + 1) := by
    intro m h
    obtain ⟨_, hfin⟩ := (hmemQ _ _).mp h
    have hinj : Function.Injective (fun n => Nat.pair m n) := by
      intro a b hab
      have h3 := congrArg Nat.unpair hab
      simp only [Nat.unpair_pair, Prod.mk.injEq] at h3
      exact h3.2
    refine (Set.infinite_range_of_injective hinj).mono ?_ hfin
    rintro _ ⟨n, rfl⟩
    refine ⟨?_, ?_⟩
    · show (Nat.unpair (Nat.pair m n)).1 < m + 1
      rw [Nat.unpair_pair]
      omega
    · show coeff (Finsupp.single (Nat.pair m n) 1) (F m) ≠ 0
      rw [hF1]
      exact one_ne_zero
  let J : Ideal (MvPowerSeries ℕ k ⧸ variableIdeal k) :=
    Ideal.map (Ideal.Quotient.mk (variableIdeal k))
      (RingHom.ker (constantCoeff : MvPowerSeries ℕ k →+* k))
  let N : ℕ → Submodule (MvPowerSeries ℕ k ⧸ variableIdeal k) J := fun m =>
    Submodule.comap (Submodule.subtype J) (Ideal.map (Ideal.Quotient.mk (variableIdeal k)) (Q m))
  have key : ∀ m, N (m + 1) < N m := by
    intro m
    refine lt_of_le_of_ne (Submodule.comap_mono (Ideal.map_mono (hanti m))) ?_
    intro heq
    have hy : Ideal.Quotient.mk (variableIdeal k) (F m) ∈ J :=
      Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr (hFconst m))
    have h1 : (⟨_, hy⟩ : J) ∈ N m := Submodule.mem_comap.mpr (Ideal.mem_map_of_mem _ (hFQ m))
    rw [← heq] at h1
    obtain ⟨g, hg, hgF⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp
      (Submodule.mem_comap.mp h1)
    have h2 : g - F m ∈ variableIdeal k := Ideal.Quotient.eq.mp hgF
    have h3 := (Q (m + 1)).sub_mem hg (hIQ (m + 1) h2)
    rw [sub_sub_cancel] at h3
    exact hFQ' m h3
  obtain ⟨_, ⟨m, rfl⟩, hmin⟩ := IsArtinian.set_has_minimal (Set.range N) (Set.range_nonempty N)
  exact hmin _ ⟨m + 1, rfl⟩ (key m)
