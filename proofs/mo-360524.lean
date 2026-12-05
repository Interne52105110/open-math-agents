import OMAStatements.S_mo_360524
import Mathlib

/-!
The whole statement follows from `conwayMul x y = x * y`. Indeed
`x * y - opt x y a b = (x - a) * (y - b)`, so lower options lie below `x * y`, upper options lie
above it, and rational options arbitrarily close to `x * y` exist on both sides.
-/

theorem OMA.solution : type_of% @OMA.S_mo_360524.main := by
  have hI : ∀ (x y : ℝ) (a b : ℚ), x * y - OMA.S_mo_360524.opt x y a b = (x - a) * (y - b) := by
    intro x y a b
    simp only [OMA.S_mo_360524.opt, Rat.smul_def, Rat.cast_mul]
    ring
  have hLo : ∀ x y t, OMA.S_mo_360524.lower x y t → t < x * y := by
    rintro x y t ⟨a, b, h, rfl⟩
    have h0 := hI x y a b
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : 0 < (x - a) * (y - b) := mul_pos (by linarith) (by linarith)
      linarith
    · have : 0 < (x - a) * (y - b) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      linarith
  have hUp : ∀ x y t, OMA.S_mo_360524.upper x y t → x * y < t := by
    rintro x y t ⟨a, b, h, rfl⟩
    have h0 := hI x y a b
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have : (x - a) * (y - b) < 0 := mul_neg_of_pos_of_neg (by linarith) (by linarith)
      linarith
    · have : (x - a) * (y - b) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
      linarith
  have hL : ∀ x y c, c < x * y → ∃ t, OMA.S_mo_360524.lower x y t ∧ c < t := by
    intro x y c hc
    obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ x * y - c :=
      ⟨min 1 (x * y - c), lt_min one_pos (by linarith), min_le_left _ _, min_le_right _ _⟩
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - η < x by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show y - η < y by linarith)
    refine ⟨OMA.S_mo_360524.opt x y a b, ⟨a, b, Or.inl ⟨ha2, hb2⟩, rfl⟩, ?_⟩
    have h0 := hI x y a b
    have h3 : (x - a) * (y - b) < η * η :=
      mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
    have h4 : η * η ≤ η := mul_le_of_le_one_left hη0.le hη1
    linarith
  have hU : ∀ x y c, x * y < c → ∃ t, OMA.S_mo_360524.upper x y t ∧ t < c := by
    intro x y c hc
    obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ c - x * y :=
      ⟨min 1 (c - x * y), lt_min one_pos (by linarith), min_le_left _ _, min_le_right _ _⟩
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x - η < x by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show y < y + η by linarith)
    refine ⟨OMA.S_mo_360524.opt x y a b, ⟨a, b, Or.inl ⟨ha2, hb1⟩, rfl⟩, ?_⟩
    have h0 := hI x y a b
    have h3 : (x - a) * (b - y) < η * η :=
      mul_lt_mul'' (by linarith) (by linarith) (by linarith) (by linarith)
    have h4 : η * η ≤ η := mul_le_of_le_one_left hη0.le hη1
    have h5 : (x - a) * (y - b) = -((x - a) * (b - y)) := by ring
    linarith
  have hM : ∀ x y, OMA.S_mo_360524.conwayMul x y = x * y := by
    intro x y
    unfold OMA.S_mo_360524.conwayMul
    apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
    · obtain ⟨t, ht, -⟩ := hL x y (x * y - 1) (by linarith)
      exact ⟨t, ht⟩
    · intro t ht
      exact (hLo x y t ht).le
    · intro w hw
      obtain ⟨t, ht, hwt⟩ := hL x y w hw
      exact ⟨t, ht, hwt⟩
  have hR : ∀ x y, OMA.S_mo_360524.Represents x y (x * y) := by
    intro x y q
    refine ⟨⟨fun h => hL x y q h, ?_⟩, ⟨fun h => hU x y q h, ?_⟩⟩
    · rintro ⟨t, ht, hqt⟩
      exact hqt.trans (hLo x y t ht)
    · rintro ⟨t, ht, htq⟩
      exact (hUp x y t ht).trans htq
  have hR' : ∀ x y z, OMA.S_mo_360524.Represents x y z → z = x * y := by
    intro x y z hrep
    by_contra hne
    rcases Ne.lt_or_gt hne with h | h
    · obtain ⟨q, hzq, hqxy⟩ := exists_rat_btwn h
      obtain ⟨t, ht, htq⟩ := (hrep q).2.mp hzq
      linarith [hUp x y t ht]
    · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      obtain ⟨t, ht, hqt⟩ := (hrep q).1.mp hq2
      linarith [hLo x y t ht]
  refine ⟨fun x y => ?_, fun x y z => ⟨fun h => ?_, fun h => ?_⟩, fun x y z => ?_⟩
  · rw [hM]
    exact hR x y
  · rw [hM]
    exact hR' x y z h
  · rw [h, hM]
    exact hR x y
  · simp only [hM]
    ring
