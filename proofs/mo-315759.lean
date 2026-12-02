import OMAStatements.S_mo_315759
import Mathlib

/-!
Choose indices `m i ≥ i` with `2 ^ i ≤ a (m i) / b (m i)`, so that `a (m i) > 0`, and let `φ` take
the value `m i` on a block of `N i = ⌊1 / a (m i)⌋₊ + 1` consecutive integers. Each block adds at
least `1` to the series of `a ∘ φ`, whose partial sums are therefore unbounded, and at most
`(1 + C) / 2 ^ i` to the series of `b ∘ φ`, whose partial sums stay below `2 * (1 + C)`.
The lemma `block_sum` builds the blocks: the index of the block containing `j` is given by
`Nat.find`, and sums over the first `k` blocks are computed by induction on `k`.
-/

private lemma block_sum (N : ℕ → ℕ) (hN : ∀ i, 1 ≤ N i) :
    ∃ idx : ℕ → ℕ, ∃ S : ℕ → ℕ, (∀ K j, S K ≤ j → K ≤ idx j) ∧ (∀ k, k ≤ S k) ∧
      ∀ (f : ℕ → ℝ) (k : ℕ), ∑ j ∈ Finset.range (S k), f (idx j)
        = ∑ i ∈ Finset.range k, (N i : ℝ) * f i := by
  obtain ⟨S, hS0, hSs⟩ : ∃ S : ℕ → ℕ, S 0 = 0 ∧ ∀ k, S (k + 1) = S k + N k :=
    ⟨fun k => ∑ i ∈ Finset.range k, N i, Finset.sum_range_zero _,
      fun k => Finset.sum_range_succ _ k⟩
  have hmono : Monotone S :=
    monotone_nat_of_le_succ (fun k => by rw [hSs]; exact Nat.le_add_right _ _)
  have hge : ∀ k, k ≤ S k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h1 := hN k
      have h2 := hSs k
      omega
  have hp : ∀ j, ∃ i, j < S (i + 1) := fun j => ⟨j, Nat.lt_of_succ_le (hge (j + 1))⟩
  obtain ⟨idx, hidx⟩ : ∃ idx : ℕ → ℕ, ∀ j, idx j = Nat.find (hp j) := ⟨_, fun _ => rfl⟩
  refine ⟨idx, S, ?_, hge, ?_⟩
  · intro K j hj
    rw [hidx, Nat.le_find_iff]
    intro n hn hlt
    have hlt' : j < S (n + 1) := hlt
    have h1 : S (n + 1) ≤ S K := hmono (show n + 1 ≤ K by omega)
    omega
  · intro f k
    induction k with
    | zero => simp [hS0]
    | succ k ih =>
      have hblock : ∀ x ∈ Finset.range (N k), f (idx (S k + x)) = f k := by
        intro x hx
        have hx' := Finset.mem_range.1 hx
        have h0 : idx (S k + x) = k := by
          rw [hidx, Nat.find_eq_iff]
          refine ⟨?_, fun n hn hlt => ?_⟩
          · show S k + x < S (k + 1)
            rw [hSs]
            omega
          · have hlt' : S k + x < S (n + 1) := hlt
            have h1 : S (n + 1) ≤ S k := hmono (show n + 1 ≤ k by omega)
            omega
        rw [h0]
      have h1 : ∑ j ∈ Finset.range (S k + N k), f (idx j)
          = ∑ j ∈ Finset.range (S k), f (idx j)
            + ∑ x ∈ Finset.range (N k), f (idx (S k + x)) :=
        Finset.sum_range_add _ _ _
      have h2 : ∑ x ∈ Finset.range (N k), f (idx (S k + x)) = (N k : ℝ) * f k := by
        rw [Finset.sum_congr rfl hblock, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hSs, h1, h2, ih, Finset.sum_range_succ]

theorem OMA.solution : type_of% @OMA.S_mo_315759.main := by
  intro a b C hab hb hlim
  have hex : ∀ i : ℕ, ∃ k, i ≤ k ∧ (2 : ℝ) ^ i ≤ a k / b k := fun i =>
    ((Filter.eventually_ge_atTop i).and (hlim.eventually_ge_atTop ((2 : ℝ) ^ i))).exists
  choose m hm1 hm2 using hex
  have h2pos : ∀ i : ℕ, (0 : ℝ) < 2 ^ i := fun i => pow_pos two_pos i
  have hbm : ∀ i, b (m i) * 2 ^ i ≤ a (m i) := fun i => by
    have h := (le_div_iff₀ (hb (m i))).1 (hm2 i)
    linarith
  have ham : ∀ i, 0 < a (m i) := fun i =>
    lt_of_lt_of_le (mul_pos (hb _) (h2pos i)) (hbm i)
  obtain ⟨N, hN⟩ : ∃ N : ℕ → ℕ, ∀ i, N i = ⌊1 / a (m i)⌋₊ + 1 := ⟨_, fun _ => rfl⟩
  have hNa : ∀ i, 1 ≤ (N i : ℝ) * a (m i) := fun i => by
    have h1 : 1 / a (m i) < (N i : ℝ) := by
      rw [hN, Nat.cast_add, Nat.cast_one]
      exact Nat.lt_floor_add_one _
    exact ((div_lt_iff₀ (ham i)).1 h1).le
  have hNb : ∀ i, (N i : ℝ) * b (m i) ≤ (1 + C) * (1 / 2) ^ i := fun i => by
    have h1 : (N i : ℝ) ≤ 1 / a (m i) + 1 := by
      rw [hN, Nat.cast_add, Nat.cast_one]
      have h := Nat.floor_le (one_div_nonneg.2 (ham i).le)
      linarith
    have h3 : (N i : ℝ) * (b (m i) * 2 ^ i) ≤ (1 / a (m i) + 1) * a (m i) :=
      mul_le_mul h1 (hbm i) (mul_pos (hb _) (h2pos i)).le
        (add_nonneg (one_div_nonneg.2 (ham i).le) zero_le_one)
    have h4 : (1 / a (m i) + 1) * a (m i) = 1 + a (m i) := by
      rw [add_mul, one_div, inv_mul_cancel₀ (ham i).ne', one_mul]
    have h5 := (hab (m i)).2
    rw [one_div_pow, mul_one_div, le_div_iff₀ (h2pos i)]
    linarith
  obtain ⟨idx, S, hidx, hS, hsum⟩ :=
    block_sum N (fun i => by rw [hN]; exact Nat.le_add_left 1 _)
  refine ⟨fun j => m (idx j), ?_, ?_, ?_⟩
  · exact Filter.tendsto_atTop_atTop.2
      (fun K => ⟨S K, fun j hj => le_trans (hidx K j hj) (hm1 _)⟩)
  · intro hs
    obtain ⟨k, hk⟩ := exists_nat_gt (∑' j, a (m (idx j)))
    have h1 : ∑ j ∈ Finset.range (S k), a (m (idx j)) ≤ ∑' j, a (m (idx j)) :=
      hs.sum_le_tsum _ (fun _ _ => (hab _).1)
    have h2 : ∑ j ∈ Finset.range (S k), a (m (idx j))
        = ∑ i ∈ Finset.range k, (N i : ℝ) * a (m i) := hsum (fun i => a (m i)) k
    have h3 : ∑ _i ∈ Finset.range k, (1 : ℝ) ≤ ∑ i ∈ Finset.range k, (N i : ℝ) * a (m i) :=
      Finset.sum_le_sum (fun i _ => hNa i)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h3
    linarith
  · refine summable_of_sum_range_le (c := 2 * (1 + C)) (fun _ => (hb _).le) (fun n => ?_)
    calc ∑ j ∈ Finset.range n, b (m (idx j))
        ≤ ∑ j ∈ Finset.range (S n), b (m (idx j)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 (hS n))
            (fun _ _ _ => (hb _).le)
      _ = ∑ i ∈ Finset.range n, (N i : ℝ) * b (m i) := hsum (fun i => b (m i)) n
      _ ≤ ∑ i ∈ Finset.range n, (1 + C) * (1 / 2) ^ i := Finset.sum_le_sum (fun i _ => hNb i)
      _ = (1 + C) * ∑ i ∈ Finset.range n, (1 / (2 : ℝ)) ^ i := (Finset.mul_sum _ _ _).symm
      _ ≤ (1 + C) * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le n)
            (by linarith [(hab 0).1, (hab 0).2])
      _ = 2 * (1 + C) := mul_comm _ _
