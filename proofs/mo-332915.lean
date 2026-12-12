import OMAStatements.S_mo_332915
import Mathlib

/-!
`cantorSet` is closed (Mathlib). Its interior is empty: by self-similarity
(`cantorSet_eq_union_halves`) and the gap `(1/3, 2/3)`, an interval `[a, b] ⊆ cantorSet`
can be scaled by `3` while staying inside, so `3 ^ k * (b - a) ≤ 1` for all `k`.
Hence the complement is open and dense. In `ℂ`, the image is closed (`ofReal` is an isometry)
and has empty interior since moving off the real axis leaves it.
-/

theorem OMA.solution : type_of% @OMA.S_mo_332915.main := by
  have hgap : ∀ y ∈ cantorSet, y ≤ 1 / 3 ∨ 2 / 3 ≤ y := by
    intro y hy
    rw [cantorSet_eq_union_halves] at hy
    rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · left
      have := (cantorSet_subset_unitInterval hx).2
      show x / 3 ≤ 1 / 3
      linarith
    · right
      have := (cantorSet_subset_unitInterval hx).1
      show 2 / 3 ≤ (2 + x) / 3
      linarith
  have key : ∀ k : ℕ, ∀ a b : ℝ, a < b → Set.Icc a b ⊆ cantorSet →
      (3 : ℝ) ^ k * (b - a) ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro a b hab hsub
      have ha := cantorSet_subset_unitInterval (hsub ⟨le_rfl, hab.le⟩)
      have hb := cantorSet_subset_unitInterval (hsub ⟨hab.le, le_rfl⟩)
      rw [pow_zero, one_mul]
      linarith [ha.1, hb.2]
    | succ k ih =>
      intro a b hab hsub
      rcases le_or_gt b (1 / 3) with hb | hb
      · have hsub' : Set.Icc (3 * a) (3 * b) ⊆ cantorSet := by
          intro z hz
          have hz3 : z / 3 ∈ cantorSet := hsub ⟨by linarith [hz.1], by linarith [hz.2]⟩
          rw [cantorSet_eq_union_halves] at hz3
          rcases hz3 with ⟨x, hx, hxz⟩ | ⟨x, hx, hxz⟩
          · have h' : x / 3 = z / 3 := hxz
            have hxz' : x = z := by linarith
            rw [← hxz']
            exact hx
          · have h' : (2 + x) / 3 = z / 3 := hxz
            have := (cantorSet_subset_unitInterval hx).1
            exfalso
            linarith [hz.2]
        have := ih (3 * a) (3 * b) (by linarith) hsub'
        calc (3 : ℝ) ^ (k + 1) * (b - a) = 3 ^ k * (3 * b - 3 * a) := by ring
          _ ≤ 1 := this
      · rcases lt_or_ge a (2 / 3) with ha | ha
        · exfalso
          have ht : max a (min b (1 / 2)) ∈ Set.Icc a b :=
            ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
          rcases hgap _ (hsub ht) with h | h
          · have h1 : min b (1 / 2) ≤ max a (min b (1 / 2)) := le_max_right _ _
            have h2 : 1 / 3 < min b (1 / 2) := lt_min hb (by norm_num)
            linarith
          · have h1 : max a (min b (1 / 2)) < 2 / 3 :=
              max_lt ha (lt_of_le_of_lt (min_le_right _ _) (by norm_num))
            linarith
        · have hsub' : Set.Icc (3 * a - 2) (3 * b - 2) ⊆ cantorSet := by
            intro z hz
            have hz3 : (2 + z) / 3 ∈ cantorSet :=
              hsub ⟨by linarith [hz.1], by linarith [hz.2]⟩
            rw [cantorSet_eq_union_halves] at hz3
            rcases hz3 with ⟨x, hx, hxz⟩ | ⟨x, hx, hxz⟩
            · have h' : x / 3 = (2 + z) / 3 := hxz
              have := (cantorSet_subset_unitInterval hx).2
              exfalso
              linarith [hz.1]
            · have h' : (2 + x) / 3 = (2 + z) / 3 := hxz
              have hxz' : x = z := by linarith
              rw [← hxz']
              exact hx
          have := ih (3 * a - 2) (3 * b - 2) (by linarith) hsub'
          calc (3 : ℝ) ^ (k + 1) * (b - a) = 3 ^ k * ((3 * b - 2) - (3 * a - 2)) := by ring
            _ ≤ 1 := this
  have hint : interior cantorSet = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx)
    have hsub : Set.Icc (x - ε / 2) (x + ε / 2) ⊆ cantorSet := by
      intro y hy
      apply interior_subset
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ε) (by norm_num : (1 : ℝ) < 3)
    have h1 := key k _ _ (by linarith) hsub
    have h2 : (3 : ℝ) ^ k * (x + ε / 2 - (x - ε / 2)) = 3 ^ k * ε := by ring
    have h3 : 1 < 3 ^ k * ε := by rwa [div_lt_iff₀ hε] at hk
    linarith
  have hclosedC : IsClosed (Complex.ofReal '' cantorSet) :=
    Complex.isometry_ofReal.isClosedEmbedding.isClosedMap _ isClosed_cantorSet
  have hC2 : interior (Complex.ofReal '' cantorSet) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨r0, _, hr0⟩ := interior_subset hz
    have hcont : Continuous (fun t : ℝ => z + (t : ℂ) * Complex.I) := by fun_prop
    have hmem : (fun t : ℝ => z + (t : ℂ) * Complex.I) ⁻¹'
        interior (Complex.ofReal '' cantorSet) ∈ nhds (0 : ℝ) := by
      apply hcont.continuousAt.preimage_mem_nhds
      rw [Complex.ofReal_zero, zero_mul, add_zero]
      exact isOpen_interior.mem_nhds hz
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
    have ht : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
      linarith
    have hin : z + ((δ / 2 : ℝ) : ℂ) * Complex.I ∈ Complex.ofReal '' cantorSet :=
      interior_subset (hball ht)
    obtain ⟨r, _, hr⟩ := hin
    have h1 : (z + ((δ / 2 : ℝ) : ℂ) * Complex.I).im = δ / 2 := by
      rw [← hr0]
      simp
    rw [← hr, Complex.ofReal_im] at h1
    linarith
  exact ⟨⟨isClosed_cantorSet, hint⟩,
    ⟨isClosed_cantorSet.isOpen_compl, interior_eq_empty_iff_dense_compl.mp hint⟩,
    ⟨hclosedC.isOpen_compl, interior_eq_empty_iff_dense_compl.mp hC2⟩⟩
