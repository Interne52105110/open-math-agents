import OMAStatements.S_mo_349626
import Mathlib

/-!
Counterexample: centers and radii c n = r n = n + 1. The disks are nested and their union S
contains the open right half-plane and the origin, but no other point of the vertical axis.
A compact neighbourhood of the origin in S would contain the points (ε/2/(m+1), ε/2), whose
limit (0, ε/2) lies outside S, contradicting closedness of its image in the plane.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349626.main) := by
  intro h
  have hmem : ∀ (n : ℕ) (p : ℝ × ℝ),
      p ∈ OMA.S_mo_349626.circleDisk ((n : ℝ) + 1) ((n : ℝ) + 1) ↔
        p.1 ^ 2 + p.2 ^ 2 ≤ 2 * ((n : ℝ) + 1) * p.1 := by
    intro n p
    change (p.1 - ((n : ℝ) + 1)) ^ 2 + p.2 ^ 2 ≤ ((n : ℝ) + 1) ^ 2 ↔ _
    constructor <;> intro hp <;> nlinarith
  have hnest : ∀ n : ℕ, OMA.S_mo_349626.circleDisk ((n : ℝ) + 1) ((n : ℝ) + 1) ⊆
      OMA.S_mo_349626.circleDisk (((n + 1 : ℕ) : ℝ) + 1) (((n + 1 : ℕ) : ℝ) + 1) := by
    intro n p hp
    rw [hmem] at hp ⊢
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hx : 0 ≤ p.1 := by
      by_contra hneg
      rw [not_le] at hneg
      nlinarith [sq_nonneg p.1, sq_nonneg p.2]
    push_cast
    nlinarith
  have hX : WeaklyLocallyCompactSpace
      {p : ℝ × ℝ // p ∈ ⋃ n : ℕ, OMA.S_mo_349626.circleDisk ((n : ℝ) + 1) ((n : ℝ) + 1)} :=
    h (fun n => (n : ℝ) + 1) (fun n => (n : ℝ) + 1)
      (fun n => by show (0 : ℝ) < (n : ℝ) + 1; positivity) hnest
  have hin : ∀ p : ℝ × ℝ, 0 < p.1 →
      p ∈ ⋃ n : ℕ, OMA.S_mo_349626.circleDisk ((n : ℝ) + 1) ((n : ℝ) + 1) := by
    intro p hp
    obtain ⟨n, hn⟩ := exists_nat_gt ((p.1 ^ 2 + p.2 ^ 2) / (2 * p.1))
    refine Set.mem_iUnion.2 ⟨n, (hmem n p).2 ?_⟩
    rw [div_lt_iff₀ (by positivity)] at hn
    nlinarith
  have hout : ∀ y : ℝ, y ≠ 0 →
      ((0 : ℝ), y) ∉ ⋃ n : ℕ, OMA.S_mo_349626.circleDisk ((n : ℝ) + 1) ((n : ℝ) + 1) := by
    intro y hy hm
    obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hm
    rw [hmem] at hn
    have h2 : (0 : ℝ) ^ 2 + y ^ 2 ≤ 2 * ((n : ℝ) + 1) * 0 := hn
    have h3 : y ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg y)
    exact hy ((pow_eq_zero_iff two_ne_zero).1 h3)
  have hin0 : ((0 : ℝ), (0 : ℝ)) ∈
      ⋃ n : ℕ, OMA.S_mo_349626.circleDisk ((n : ℝ) + 1) ((n : ℝ) + 1) :=
    Set.mem_iUnion.2 ⟨0, (hmem 0 _).2 (by norm_num)⟩
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds
    (⟨((0 : ℝ), (0 : ℝ)), hin0⟩ :
      {p : ℝ × ℝ // p ∈ ⋃ n : ℕ, OMA.S_mo_349626.circleDisk ((n : ℝ) + 1) ((n : ℝ) + 1)})
  rw [mem_nhds_subtype] at hKn
  obtain ⟨u, hu, hsub⟩ := hKn
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
  have hclosed : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  have hpm : ∀ m : ℕ, (ε / 2 / ((m : ℝ) + 1), ε / 2) ∈ Subtype.val '' K := by
    intro m
    have hpos : 0 < ε / 2 / ((m : ℝ) + 1) := by positivity
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hle : ε / 2 / ((m : ℝ) + 1) ≤ ε / 2 := div_le_self (by positivity) (by linarith)
    refine ⟨⟨_, hin _ hpos⟩, hsub (hball
      (show (ε / 2 / ((m : ℝ) + 1), ε / 2) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) ε from ?_)), rfl⟩
    simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨by rw [abs_lt]; constructor <;> linarith, by rw [abs_lt]; constructor <;> linarith⟩
  have ht : Filter.Tendsto (fun m : ℕ => (ε / 2 / ((m : ℝ) + 1), ε / 2)) Filter.atTop
      (nhds ((0 : ℝ), ε / 2)) := by
    refine Filter.Tendsto.prodMk_nhds ?_ tendsto_const_nhds
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (ε / 2)
    rw [mul_zero] at h1
    refine h1.congr (fun m => ?_)
    rw [mul_one_div]
  have hlim : ((0 : ℝ), ε / 2) ∈ Subtype.val '' K :=
    hclosed.mem_of_tendsto ht (Filter.Eventually.of_forall hpm)
  obtain ⟨q, _, hq⟩ := hlim
  have hq2 := q.2
  rw [hq] at hq2
  exact hout _ (half_pos hε).ne' hq2
