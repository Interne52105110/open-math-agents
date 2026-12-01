import OMAStatements.S_mo_477021

/-!
Let `δ > 0` be at most `1` and at most the distance of every `x k` different from `0` and `1` to
the two endpoints, and let `N > 2 / δ`. Given a bound `M`, the pigeonhole principle applied to
the points `(frac (j (M + 1) x k))_k`, `j = 0, ..., N ^ n`, in the `N ^ n` boxes of side `1 / N`
gives `a < b` such that `D = (b - a) (M + 1)` satisfies `|D x k - z k| < 1 / N < δ / 2` for
integers `z k`. Then `L = D + 1 > M` works with `c = δ / 2`: for `x k ∉ {0, 1}` and every
integer `l`, `|L x k - l| ≥ |x k - (l - z k)| - |D x k - z k| ≥ δ - δ / 2`, while for
`x k ∈ {0, 1}` and `1 ≤ l ≤ L - 1` the distance `|L x k - l|` is at least `1`.
-/

namespace MO477021

theorem close (N : ℕ) (hN : 0 < N) (u v : ℝ)
    (h : ⌊(N : ℝ) * Int.fract u⌋₊ = ⌊(N : ℝ) * Int.fract v⌋₊) :
    ∃ z : ℤ, |v - u - z| < 1 / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ⟨⌊v⌋ - ⌊u⌋, ?_⟩
  have e : v - u - ((⌊v⌋ - ⌊u⌋ : ℤ) : ℝ) = Int.fract v - Int.fract u := by
    rw [Int.fract, Int.fract]
    push_cast
    ring
  rw [e]
  have hu0 : 0 ≤ (N : ℝ) * Int.fract u := mul_nonneg hN'.le (Int.fract_nonneg u)
  have hv0 : 0 ≤ (N : ℝ) * Int.fract v := mul_nonneg hN'.le (Int.fract_nonneg v)
  have hu1 := Nat.floor_le hu0
  have hu2 := Nat.lt_floor_add_one ((N : ℝ) * Int.fract u)
  have hv1 := Nat.floor_le hv0
  have hv2 := Nat.lt_floor_add_one ((N : ℝ) * Int.fract v)
  rw [h] at hu1 hu2
  rw [abs_sub_lt_iff]
  constructor
  · rw [lt_div_iff₀ hN']
    nlinarith
  · rw [lt_div_iff₀ hN']
    nlinarith

theorem far (x δ : ℝ) (h0 : δ ≤ x) (h1 : δ ≤ 1 - x) (m : ℤ) : δ ≤ |x - m| := by
  rw [le_abs]
  rcases le_or_gt m 0 with h | h
  · left
    have : (m : ℝ) ≤ 0 := by exact_mod_cast h
    linarith
  · right
    have : (1 : ℝ) ≤ m := by exact_mod_cast h
    linarith

end MO477021

open MO477021 in
theorem OMA.solution : type_of% @OMA.S_mo_477021.main := by
  classical
  intro n x hx
  -- a lower bound for the distances to the endpoints
  obtain ⟨δ, hδ0, hδ1, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ k, x k ≠ 0 → x k ≠ 1 → δ ≤ x k ∧ δ ≤ 1 - x k := by
    have hd : ∀ k, 0 < min (if x k = 0 then 1 else x k) (if x k = 1 then 1 else 1 - x k) := by
      intro k
      have h := hx k
      refine lt_min ?_ ?_
      · split_ifs with h0
        · exact one_pos
        · exact lt_of_le_of_ne h.1 (Ne.symm h0)
      · split_ifs with h1
        · exact one_pos
        · have : x k < 1 := lt_of_le_of_ne h.2 h1
          linarith
    have hS : (insert (1 : ℝ) (Finset.univ.image fun k =>
        min (if x k = 0 then 1 else x k) (if x k = 1 then 1 else 1 - x k))).Nonempty :=
      Finset.insert_nonempty _ _
    refine ⟨Finset.min' _ hS, ?_, ?_, ?_⟩
    · rcases Finset.mem_insert.mp (Finset.min'_mem _ hS) with h | h
      · rw [h]
        exact one_pos
      · obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
        rw [← hk]
        exact hd k
    · exact Finset.min'_le _ 1 (Finset.mem_insert_self _ _)
    · intro k h0 h1
      have hle := Finset.min'_le _ _ (Finset.mem_insert_of_mem (b := (1 : ℝ))
        (Finset.mem_image_of_mem (fun k =>
          min (if x k = 0 then 1 else x k) (if x k = 1 then 1 else 1 - x k)) (Finset.mem_univ k)))
      have e : min (if x k = 0 then 1 else x k) (if x k = 1 then 1 else 1 - x k)
          = min (x k) (1 - x k) := by
        rw [if_neg h0, if_neg h1]
      have hle' := hle.trans e.le
      exact ⟨hle'.trans (min_le_left _ _), hle'.trans (min_le_right _ _)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
  have hN' : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hNpos : 0 < N := by exact_mod_cast hN'
  have hNδ : 1 / (N : ℝ) < δ / 2 := by
    rw [div_lt_iff₀ hδ0] at hN
    rw [div_lt_div_iff₀ hN' (by norm_num)]
    linarith
  refine ⟨δ / 2, by positivity, Set.infinite_of_forall_exists_gt fun M0 => ?_⟩
  -- pigeonhole
  have hfr : ∀ (j : ℕ) (k : Fin n),
      ⌊(N : ℝ) * Int.fract ((j : ℝ) * ((M0 : ℝ) + 1) * x k)⌋₊ < N := by
    intro j k
    rw [Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))]
    have := Int.fract_lt_one ((j : ℝ) * ((M0 : ℝ) + 1) * x k)
    nlinarith
  obtain ⟨a, b, hab, hfab⟩ : ∃ a b : ℕ, a < b ∧ ∀ k : Fin n,
      ⌊(N : ℝ) * Int.fract ((a : ℝ) * ((M0 : ℝ) + 1) * x k)⌋₊
        = ⌊(N : ℝ) * Int.fract ((b : ℝ) * ((M0 : ℝ) + 1) * x k)⌋₊ := by
    obtain ⟨p, q, hpq, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun (j : Fin (N ^ n + 1)) (k : Fin n) => (⟨_, hfr j k⟩ : Fin N)) (by simp)
    have hval : ∀ k : Fin n,
        ⌊(N : ℝ) * Int.fract (((p : ℕ) : ℝ) * ((M0 : ℝ) + 1) * x k)⌋₊
          = ⌊(N : ℝ) * Int.fract (((q : ℕ) : ℝ) * ((M0 : ℝ) + 1) * x k)⌋₊ :=
      fun k => congrArg Fin.val (congrFun hf k)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with h | h
    · exact ⟨p, q, h, hval⟩
    · exact ⟨q, p, h, fun k => (hval k).symm⟩
  refine ⟨(b - a) * (M0 + 1) + 1, ⟨Nat.succ_pos _, fun k l hl => ?_⟩, ?_⟩
  · have hl' := Finset.mem_Icc.mp hl
    rw [Nat.add_sub_cancel] at hl'
    have hLeq : (((b - a) * (M0 + 1) + 1 : ℕ) : ℝ) = ((b : ℝ) - a) * ((M0 : ℝ) + 1) + 1 := by
      push_cast [Nat.cast_sub hab.le]
      ring
    have hLpos : (0 : ℝ) < (((b - a) * (M0 + 1) + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl'.1
    have hl2 : (l : ℝ) + 1 ≤ (((b - a) * (M0 + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ hl'.2
    have e : x k - (l : ℝ) / (((b - a) * (M0 + 1) + 1 : ℕ) : ℝ)
        = ((((b - a) * (M0 + 1) + 1 : ℕ) : ℝ) * x k - l) / (((b - a) * (M0 + 1) + 1 : ℕ) : ℝ) := by
      field_simp
    rw [e, abs_div, abs_of_pos hLpos]
    gcongr
    by_cases h0 : x k = 0
    · rw [h0, mul_zero, zero_sub, abs_neg, abs_of_nonneg (by linarith)]
      linarith
    by_cases h1 : x k = 1
    · rw [h1, mul_one, abs_of_nonneg (by linarith)]
      linarith
    obtain ⟨z, hz⟩ := close N hNpos _ _ (hfab k)
    obtain ⟨hd1, hd2⟩ := hδ k h0 h1
    have hfar := far (x k) δ hd1 hd2 ((l : ℤ) - z)
    have key : (((b - a) * (M0 + 1) + 1 : ℕ) : ℝ) * x k - l
        = (x k - (((l : ℤ) - z : ℤ) : ℝ))
          + ((b : ℝ) * ((M0 : ℝ) + 1) * x k - (a : ℝ) * ((M0 : ℝ) + 1) * x k - z) := by
      rw [hLeq]
      push_cast
      ring
    rw [key]
    have hz' := abs_lt.mp (hz.trans hNδ)
    rw [le_abs] at hfar ⊢
    rcases hfar with h | h
    · left
      linarith [hz'.1]
    · right
      linarith [hz'.2]
  · have h1 : 1 ≤ b - a := by omega
    have h2 : 1 * (M0 + 1) ≤ (b - a) * (M0 + 1) := Nat.mul_le_mul_right _ h1
    omega
