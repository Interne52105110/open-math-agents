import OMAStatements.S_mo_89145
import Mathlib

/-!
Each unit interval traces a segment from zero to a rational point and back.
The curve lies in countably many lines and contains a nondegenerate segment.
-/

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_89145.main := by
  let q : ℚ × ℚ → ℝ × ℝ := fun p => (p.1, p.2)
  have hd : Dense (range q) :=
    (Rat.denseRange_cast (𝕜 := ℝ)).prodMap (Rat.denseRange_cast (𝕜 := ℝ))
  have hzero := dimH_countable (countable_range q)
  refine ⟨⟨hd, hzero, fun s hs => ?_⟩, ?_⟩
  · apply hausdorffMeasure_of_dimH_lt (d := s)
    change dimH (range q) < _
    rw [hzero]
    exact_mod_cast hs
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℚ × ℚ)
  let v : ℤ → ℝ × ℝ := fun n => q (f n.toNat)
  let tent : ℝ → ℝ := fun t => min (2 * t) (2 * (1 - t))
  let γ : ℝ → ℝ × ℝ := fun t => tent (t - ⌊t⌋) • v ⌊t⌋
  have piece (n : ℤ) (t : ℝ) (ht : t ∈ Icc (n : ℝ) (n + 1)) :
      γ t = tent (t - n) • v n := by
    rcases ht.2.eq_or_lt with he | hl
    · rw [he]
      simp [γ, tent]
    · unfold γ
      rw [Int.floor_eq_iff.mpr ⟨ht.1, hl⟩]
  have cont (n : ℤ) : ContinuousOn γ (Icc (n : ℝ) (n + 1)) := by
    apply ContinuousOn.congr _ (piece n)
    unfold tent
    fun_prop
  have hits (p : ℚ × ℚ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      t • q p ∈ range γ := by
    obtain ⟨n, rfl⟩ := hf p
    refine ⟨((n : ℤ) : ℝ) + t / 2, ?_⟩
    rw [piece (n : ℤ) _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    have he : tent (((n : ℤ) : ℝ) + t / 2 - (n : ℤ)) = t := by
      unfold tent
      rw [min_eq_left (by linarith [ht.2])]
      ring
    rw [he]
    simp [v]
  refine ⟨γ, continuous_iff_continuousAt.mpr ?_, hd.mono ?_, le_antisymm ?_ ?_⟩
  · intro x
    let n := ⌊x⌋
    have hl : (n : ℝ) ≤ x := Int.floor_le x
    have hu : x < (n : ℝ) + 1 := Int.lt_floor_add_one x
    apply ((cont (n - 1)).union_of_isClosed (cont n) isClosed_Icc isClosed_Icc).continuousAt
    apply Filter.mem_of_superset (Ioo_mem_nhds (show (n : ℝ) - 1 < x by linarith) hu)
    intro y hy
    rcases le_total y (n : ℝ) with h | h
    · left
      push_cast
      exact ⟨hy.1.le, by linarith⟩
    · exact Or.inr ⟨h, hy.2.le⟩
  · rintro _ ⟨p, rfl⟩
    simpa using hits p 1 ⟨zero_le_one, le_rfl⟩
  · apply le_trans (dimH_mono (t := ⋃ n : ℤ, range (fun t : ℝ => t • v n)) ?_)
    · rw [dimH_iUnion]
      apply iSup_le
      intro n
      have h : ContDiff ℝ 1 (fun t : ℝ => t • v n) := by fun_prop
      simpa using h.dimH_range_le
    · rintro _ ⟨t, rfl⟩
      exact mem_iUnion.mpr ⟨⌊t⌋, tent (t - ⌊t⌋), rfl⟩
  · have hn : (0 : ℝ × ℝ) ≠ q (1, 0) := by
      intro h
      simpa [q] using congrArg Prod.fst h
    rw [← Real.dimH_segment hn]
    apply dimH_mono
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    rw [smul_zero, zero_add]
    exact hits _ _ ⟨hb, by linarith⟩
