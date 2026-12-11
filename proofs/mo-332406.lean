import OMAStatements.S_mo_332406
import Mathlib

/-!
Take both polytopes equal to the cross-polytope, the convex hull of the 2n points ±e_i.
By Krein–Milman (the extreme points lie in the finite generating set, so their hull is
closed) the hull of the common extreme points is the cross-polytope P itself. Suppose
P = {x | ∀ j, a j x ≤ b j}. For a sign vector s the point q = (n-1)⁻¹ • s is outside P
(its pairing with s is n/(n-1) > 1), so some inequality j(s) is violated at q. Since each
a_j (s_i e_i) ≤ b_j, this forces a_j (s_i e_i) > 0 for every i. Two different sign vectors
cannot share j, because a_j (e_i) and a_j (-e_i) cannot both be positive. So s ↦ j(s) is
injective and 2^n ≤ k.
-/

theorem OMA.solution : type_of% @OMA.S_mo_332406.main := by
  intro n hn
  obtain ⟨v, hv⟩ : ∃ v : Fin n × Bool → (Fin n → ℝ),
      ∀ p, v p = Pi.single p.1 (if p.2 then (1 : ℝ) else -1) := ⟨_, fun _ => rfl⟩
  refine ⟨v, v, ?_⟩
  intro P₁ P₂ E
  have hfin : (Set.range v).Finite := Set.finite_range v
  have hPc : IsCompact (convexHull ℝ (Set.range v)) := Set.Finite.isCompact_convexHull (𝕜 := ℝ) hfin
  have hgen : ∀ p, v p ∈ convexHull ℝ (Set.range v) :=
    fun p => subset_convexHull ℝ _ ⟨p, rfl⟩
  have hEeq : E = (convexHull ℝ (Set.range v)).extremePoints ℝ := Set.inter_self _
  have hEfin : ((convexHull ℝ (Set.range v)).extremePoints ℝ).Finite :=
    hfin.subset extremePoints_convexHull_subset
  have hEc : IsCompact (convexHull ℝ ((convexHull ℝ (Set.range v)).extremePoints ℝ)) :=
    Set.Finite.isCompact_convexHull (𝕜 := ℝ) hEfin
  have hhull : convexHull ℝ E = convexHull ℝ (Set.range v) := by
    rw [hEeq]
    exact hEc.isClosed.closure_eq.symm.trans
      (closure_convexHull_extremePoints hPc (convex_convexHull ℝ _))
  refine ⟨fun x hx => hx, ?_, ?_⟩
  · rw [hEeq]
    exact hPc.extremePoints_nonempty ⟨v (⟨0, by omega⟩, true), hgen _⟩
  · intro k a b hab
    rw [hhull] at hab
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hnpos : (0 : ℝ) < n - 1 := by linarith
    have hmem : ∀ x, x ∈ convexHull ℝ (Set.range v) ↔ ∀ j, a j x ≤ b j :=
      fun x => (congrArg (fun S => x ∈ S) hab).to_iff
    have hF1 : ∀ (s : Fin n → Bool) (x : Fin n → ℝ), x ∈ convexHull ℝ (Set.range v) →
        dotProduct (fun i => if s i then (1 : ℝ) else -1) x ≤ 1 := by
      intro s x hx
      have hconv : Convex ℝ {x : Fin n → ℝ |
          dotProduct (fun i => if s i then (1 : ℝ) else -1) x ≤ 1} :=
        convex_halfSpace_le ⟨fun x y => dotProduct_add _ x y,
          fun c x => dotProduct_smul c _ x⟩ 1
      refine convexHull_min ?_ hconv hx
      rintro _ ⟨p, rfl⟩
      show dotProduct (fun i => if s i then (1 : ℝ) else -1) (v p) ≤ 1
      rw [hv, dotProduct_single]
      split_ifs <;> norm_num
    have hq : ∀ s : Fin n → Bool, ∃ j,
        b j < a j (((n : ℝ) - 1)⁻¹ • fun i => if s i then (1 : ℝ) else -1) := by
      intro s
      by_contra hcon
      have hin : (((n : ℝ) - 1)⁻¹ • fun i => if s i then (1 : ℝ) else -1) ∈
          convexHull ℝ (Set.range v) := by
        rw [hmem]
        intro j
        by_contra hj
        exact hcon ⟨j, not_le.mp hj⟩
      have h1 := hF1 s _ hin
      rw [dotProduct_smul] at h1
      have hone : ∀ i, (if s i then (1 : ℝ) else -1) * (if s i then (1 : ℝ) else -1) = 1 := by
        intro i
        split_ifs <;> norm_num
      have h2 : ∑ i, (if s i then (1 : ℝ) else -1) * (if s i then (1 : ℝ) else -1) = n := by
        rw [Finset.sum_congr rfl (fun i _ => hone i)]
        simp
      have h1' : ((n : ℝ) - 1)⁻¹ *
          (∑ i, (if s i then (1 : ℝ) else -1) * (if s i then (1 : ℝ) else -1)) ≤ 1 := h1
      rw [h2] at h1'
      have h3 := mul_le_mul_of_nonneg_left h1' hnpos.le
      rw [← mul_assoc, mul_inv_cancel₀ hnpos.ne', one_mul, mul_one] at h3
      linarith
    choose j hj using hq
    have hpos : ∀ s i, 0 < a (j s) (Pi.single i (if s i then (1 : ℝ) else -1)) := by
      intro s i
      have hle : ∀ i', a (j s) (Pi.single i' (if s i' then (1 : ℝ) else -1)) ≤ b (j s) := by
        intro i'
        have h0 := (hmem _).mp (hgen (i', s i')) (j s)
        rwa [hv] at h0
      have hsum : a (j s) (((n : ℝ) - 1)⁻¹ • fun i => if s i then (1 : ℝ) else -1) =
          ((n : ℝ) - 1)⁻¹ *
            ∑ i', a (j s) (Pi.single i' (if s i' then (1 : ℝ) else -1)) := by
        rw [LinearMap.map_smul, smul_eq_mul,
          ← map_sum (a (j s)) (fun i' => Pi.single i' (if s i' then (1 : ℝ) else -1))
            Finset.univ,
          Finset.univ_sum_single (fun i' => if s i' then (1 : ℝ) else -1)]
      have h3 := hj s
      rw [hsum] at h3
      have h4 : ((n : ℝ) - 1) * b (j s) <
          ∑ i', a (j s) (Pi.single i' (if s i' then (1 : ℝ) else -1)) := by
        have h0 := mul_lt_mul_of_pos_left h3 hnpos
        rwa [← mul_assoc, mul_inv_cancel₀ hnpos.ne', one_mul] at h0
      have h5 : ∑ i' ∈ Finset.univ.erase i,
          a (j s) (Pi.single i' (if s i' then (1 : ℝ) else -1)) ≤
            ((n : ℝ) - 1) * b (j s) := by
        have h0 := Finset.sum_le_card_nsmul (Finset.univ.erase i)
          (fun i' => a (j s) (Pi.single i' (if s i' then (1 : ℝ) else -1))) (b (j s))
          (fun i' _ => hle i')
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one] at h0
        exact h0
      have h6 := Finset.add_sum_erase Finset.univ
        (fun i' => a (j s) (Pi.single i' (if s i' then (1 : ℝ) else -1))) (Finset.mem_univ i)
      linarith
    have hinj : Function.Injective j := by
      intro s s' hss
      by_contra hne
      obtain ⟨i, hi⟩ : ∃ i, s i ≠ s' i := by
        by_contra hcon
        exact hne (funext fun i => not_not.mp (not_exists.mp hcon i))
      have h1 := hpos s i
      have h2 := hpos s' i
      rw [← hss] at h2
      have h3 : s' i = !s i := by
        revert hi
        cases s i <;> cases s' i <;> simp
      have h4 : (if (!s i) = true then (1 : ℝ) else -1) =
          -(if s i = true then (1 : ℝ) else -1) := by
        cases s i <;> simp
      rw [h3, h4, Pi.single_neg, map_neg] at h2
      linarith
    have hcard := Fintype.card_le_of_injective j hinj
    simpa using hcard
