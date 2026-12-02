import OMAStatements.S_mo_476434
import Mathlib

/-!
Chaining lemma: if every pair at distance at most δ has values within K δ, then on a convex set
any two points x, y can be joined by n = ⌈dist x y / δ⌉ + 1 equal steps of length at most δ,
so the values differ by at most K (dist x y + 2 δ). Letting δ → 0 gives both equivalences.
-/

theorem OMA.solution : type_of% @OMA.S_mo_476434.main := by
  intro X _ _ s f hs
  have chain : ∀ δ K : ℝ, 0 < δ → 0 ≤ K → OMA.S_mo_476434.scaleBound s f δ (K * δ) →
      ∀ x ∈ s, ∀ y ∈ s, dist (f x) (f y) ≤ K * (dist x y + 2 * δ) := by
    intro δ K hδ hK hb x hx y hy
    set L := dist x y with hL
    have hL0 : 0 ≤ L := dist_nonneg
    set n : ℕ := ⌈L / δ⌉₊ + 1 with hn
    have hnpos : (0 : ℝ) < n := by positivity
    have h1 : L / δ ≤ (⌈L / δ⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈L / δ⌉₊ : ℝ) < L / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have hncast : (n : ℝ) = (⌈L / δ⌉₊ : ℝ) + 1 := by rw [hn]; push_cast; ring
    have hLd : L / δ * δ = L := by field_simp
    have hA : L ≤ n * δ := by
      have : L / δ ≤ n := by rw [hncast]; linarith
      calc L = L / δ * δ := hLd.symm
        _ ≤ n * δ := mul_le_mul_of_nonneg_right this hδ.le
    have hB : n * δ ≤ L + 2 * δ := by
      have : (n : ℝ) ≤ L / δ + 2 := by rw [hncast]; linarith
      calc (n : ℝ) * δ ≤ (L / δ + 2) * δ := mul_le_mul_of_nonneg_right this hδ.le
        _ = L + 2 * δ := by rw [add_mul, hLd]
    let z : ℕ → X := fun j => x + ((j : ℝ) / n) • (y - x)
    have hz : ∀ j, j ≤ n → z j ∈ s := by
      intro j hj
      apply hs.add_smul_sub_mem hx hy
      refine ⟨by positivity, ?_⟩
      rw [div_le_one hnpos]
      exact_mod_cast hj
    have hstep : ∀ j, dist (z j) (z (j + 1)) = L / n := by
      intro j
      rw [dist_eq_norm]
      have e : z j - z (j + 1) = (-(1 / (n : ℝ))) • (y - x) := by
        simp only [z]
        push_cast
        module
      rw [e, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), ← dist_eq_norm,
        dist_comm, ← hL]
      ring
    have hLn : L / n ≤ δ := by
      rw [div_le_iff₀ hnpos]
      linarith
    have hsum : dist (f (z 0)) (f (z n)) ≤
        ∑ i ∈ Finset.range n, dist (f (z i)) (f (z (i + 1))) :=
      dist_le_range_sum_dist (fun j => f (z j)) n
    have hz0 : z 0 = x := by simp [z]
    have hzn : z n = y := by
      simp only [z]
      rw [div_self hnpos.ne', one_smul, add_sub_cancel]
    calc dist (f x) (f y) = dist (f (z 0)) (f (z n)) := by rw [hz0, hzn]
      _ ≤ ∑ i ∈ Finset.range n, dist (f (z i)) (f (z (i + 1))) := hsum
      _ ≤ ∑ _i ∈ Finset.range n, K * δ := by
          apply Finset.sum_le_sum
          intro i hi
          have hi' : i < n := Finset.mem_range.mp hi
          exact hb (z i) (hz i hi'.le) (z (i + 1)) (hz (i + 1) hi') (by rw [hstep]; exact hLn)
      _ = n * (K * δ) := by simp
      _ ≤ K * (L + 2 * δ) := by
          rw [show (n : ℝ) * (K * δ) = K * (n * δ) by ring]
          exact mul_le_mul_of_nonneg_left hB hK
  refine ⟨⟨fun H x hx y hy => ?_, fun hc => ?_⟩, ⟨fun H => ?_, fun hn => ?_⟩⟩
  · have hd : dist (f x) (f y) ≤ 0 := by
      by_contra hc
      have hpos : 0 < dist (f x) (f y) := not_le.mp hc
      have hL0 : 0 ≤ dist x y := dist_nonneg
      obtain ⟨ε, hε, h⟩ := H (dist (f x) (f y) / (2 * (dist x y + 2))) (by positivity)
      have hδ : 0 < min (ε / 2) 1 := by positivity
      have hδ1 : min (ε / 2) 1 ≤ 1 := min_le_right _ _
      have hδε : min (ε / 2) 1 < ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hc2 := chain _ _ hδ (by positivity) (h _ hδ hδε) x hx y hy
      have e : dist (f x) (f y) / (2 * (dist x y + 2)) * (dist x y + 2) =
          dist (f x) (f y) / 2 := by
        field_simp
      have hle : dist (f x) (f y) / (2 * (dist x y + 2)) * (dist x y + 2 * min (ε / 2) 1) ≤
          dist (f x) (f y) / (2 * (dist x y + 2)) * (dist x y + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith
    exact dist_le_zero.mp hd
  · intro K hK
    refine ⟨1, one_pos, ?_⟩
    intro δ hδ _ x hx y hy _
    rw [hc x hx y hy, dist_self]
    positivity
  · rintro ⟨K₀, hL⟩
    obtain ⟨ε, hε, h⟩ := H ((K₀ : ℝ) + 1) (by positivity)
    apply h (ε / 2) (by positivity) (by linarith)
    intro x hx y hy hxy
    calc dist (f x) (f y) ≤ K₀ * dist x y := hL.dist_le_mul x hx y hy
      _ ≤ ((K₀ : ℝ) + 1) * (ε / 2) :=
          mul_le_mul (by linarith) hxy dist_nonneg (by positivity)
  · intro K hK
    by_contra hneg
    have hex : ∀ ε > (0 : ℝ), ∃ δ, 0 < δ ∧ δ < ε ∧ OMA.S_mo_476434.scaleBound s f δ (K * δ) := by
      intro ε hε
      by_contra hc
      exact hneg ⟨ε, hε, fun δ h1 h2 hsb => hc ⟨δ, h1, h2, hsb⟩⟩
    apply hn
    refine ⟨⟨K, hK.le⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
    show dist (f x) (f y) ≤ K * dist x y
    by_contra hc
    have hlt : K * dist x y < dist (f x) (f y) := not_le.mp hc
    obtain ⟨δ, hδ, hδε, hsb⟩ :=
      hex ((dist (f x) (f y) - K * dist x y) / (4 * K)) (div_pos (by linarith) (by positivity))
    have hc2 := chain δ K hδ hK.le hsb x hx y hy
    have e : K * ((dist (f x) (f y) - K * dist x y) / (4 * K)) =
        (dist (f x) (f y) - K * dist x y) / 4 := by
      field_simp
    have hKd : K * δ < K * ((dist (f x) (f y) - K * dist x y) / (4 * K)) :=
      mul_lt_mul_of_pos_left hδε hK
    nlinarith
