import OMAStatements.S_mo_330412
import Mathlib

/-!
Let D x = det (A x). D is continuous, odd (n is odd), and nonzero on every nonzero vector.
Along the segments from e_a to e_b and from e_b to -e_a it never vanishes, so by the
intermediate value theorem D keeps its sign from e_a to -e_a; but D (-e_a) = -D (e_a).
-/

theorem OMA.solution : type_of% @OMA.S_mo_330412.main := by
  rintro n hodd hn ⟨A, hA⟩
  let D : (Fin n → ℝ) → ℝ := fun x => (A x).det
  have hDc : Continuous D := (LinearMap.continuous_of_finiteDimensional A).matrix_det
  have hneg : ∀ x, D (-x) = - D x := by
    intro x
    show (A (-x)).det = -(A x).det
    rw [map_neg, Matrix.det_neg, Fintype.card_fin, hodd.neg_one_pow, neg_one_mul]
  have hnz : ∀ x : Fin n → ℝ, (∃ i, x i ≠ 0) → D x ≠ 0 := by
    rintro x ⟨i, hi⟩ h0
    have hpos : 0 < ∑ j, (x j) ^ 2 :=
      Finset.sum_pos' (fun j _ => sq_nonneg (x j)) ⟨i, Finset.mem_univ _, by positivity⟩
    have h := hA x
    have h2 : (A x).det = 0 := h0
    rw [h2, zero_pow two_ne_zero] at h
    linarith [pow_pos hpos n]
  have hsign : ∀ F : (Fin n → ℝ) → ℝ, Continuous F → ∀ u w : Fin n → ℝ,
      (∀ t ∈ Set.Icc (0:ℝ) 1, F ((1 - t) • u + t • w) ≠ 0) → 0 < F u → 0 < F w := by
    intro F hF u w hne hu
    by_contra hw
    rw [not_lt] at hw
    have hc : Continuous fun t : ℝ => (1 - t) • u + t • w := by fun_prop
    have hg : ContinuousOn (fun t : ℝ => F ((1 - t) • u + t • w)) (Set.Icc 0 1) :=
      (hF.comp hc).continuousOn
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' zero_le_one hg
      (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by simpa using hw, by simpa using hu.le⟩)
    exact hne t ht hgt
  have hseg : ∀ a b : Fin n, a ≠ b → ∀ c : ℝ, c ≠ 0 → ∀ t ∈ Set.Icc (0:ℝ) 1,
      D ((1 - t) • Pi.single a 1 + t • Pi.single b c) ≠ 0 := by
    intro a b hab c hc t _
    apply hnz
    by_cases ht : t = 1
    · refine ⟨b, ?_⟩
      show ((1 - t) • Pi.single a (1:ℝ) + t • Pi.single b c : Fin n → ℝ) b ≠ 0
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_of_ne hab.symm,
        Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, ht, one_mul]
      exact hc
    · refine ⟨a, ?_⟩
      show ((1 - t) • Pi.single a (1:ℝ) + t • Pi.single b c : Fin n → ℝ) a ≠ 0
      rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne hab, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
      exact sub_ne_zero.2 (Ne.symm ht)
  obtain ⟨a, b, hab⟩ : ∃ a b : Fin n, a ≠ b :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => absurd (congrArg Fin.val h) zero_ne_one⟩
  have hD0 : D (Pi.single a 1) ≠ 0 := hnz _ ⟨a, by simp⟩
  have seg1 := hseg a b hab 1 one_ne_zero
  have seg2 := hseg b a hab.symm (-1) (by norm_num)
  have hmid : D (Pi.single a (-1)) = - D (Pi.single a 1) := by
    rw [Pi.single_neg, hneg]
  rcases lt_or_gt_of_ne hD0 with hlt | hgt
  · have hF : Continuous (fun x => -D x) := hDc.neg
    have s1 := hsign (fun x => -D x) hF (Pi.single a 1) (Pi.single b 1)
      (fun t ht => neg_ne_zero.2 (seg1 t ht)) (neg_pos.2 hlt)
    have s2 := hsign (fun x => -D x) hF (Pi.single b 1) (Pi.single a (-1))
      (fun t ht => neg_ne_zero.2 (seg2 t ht)) s1
    have s3 : 0 < -D (Pi.single a (-1)) := s2
    rw [hmid] at s3
    linarith
  · have s1 := hsign D hDc (Pi.single a 1) (Pi.single b 1) seg1 hgt
    have s2 := hsign D hDc (Pi.single b 1) (Pi.single a (-1)) seg2 s1
    rw [hmid] at s2
    linarith
