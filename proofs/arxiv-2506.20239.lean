import OMAStatements.S_arxiv_2506_20239
import Mathlib

/-!
For 0 < h₁ ≤ h₂, each score a / (m + h₂) is at most a / (m + h₁), and h₁ * a / (m + h₁) is at most
h₂ * a / (m + h₂). So both score sets are bounded or both are not (sSup = 0), and
sSup S₂ ≤ sSup S₁, h₁ sSup S₁ ≤ h₂ sSup S₂. Passing to the infimum of ratios (which lie in [0, 1]
together with 1) gives κ h₂ ≤ κ h₁ and h₁ κ h₁ ≤ h₂ κ h₂. Everything follows: the last inequality
directly, positivity, and continuity from |κ x - κ y| ≤ |x - y| / y.
-/

open OMA.S_arxiv_2506_20239 in
open MeasureTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_arxiv_2506_20239.main := by
  intro α _ μ _ tests m _ κ
  have e1 : ∀ a mm h1 h2 : ℝ, 0 ≤ a → 0 ≤ mm → 0 < h1 → h1 ≤ h2 →
      a / (mm + h2) ≤ a / (mm + h1) := fun a mm h1 h2 ha hm h1p hle =>
    div_le_div_of_nonneg_left ha (by linarith) (by linarith)
  have e2 : ∀ a mm h1 h2 : ℝ, 0 ≤ a → 0 ≤ mm → 0 < h1 → h1 ≤ h2 →
      h1 * (a / (mm + h1)) ≤ h2 * (a / (mm + h2)) := by
    intro a mm h1 h2 ha hm h1p hle
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg ha hm) (sub_nonneg.2 hle)]
  have sc_nonneg : ∀ (f : α → ℝ) (h : ℝ), 0 < h → ∀ y ∈ scores μ tests f h, 0 ≤ y := by
    intro f h hh y hy
    rcases hy with rfl | ⟨C, -, -, rfl⟩
    · exact le_rfl
    · exact div_nonneg (norm_nonneg _) (add_nonneg measureReal_nonneg hh.le)
  have i1 : ∀ (f : α → ℝ) (h1 h2 : ℝ), 0 < h1 → h1 ≤ h2 →
      ∀ y ∈ scores μ tests f h2, ∃ x ∈ scores μ tests f h1, y ≤ x := by
    intro f h1 h2 hp hle y hy
    rcases hy with rfl | ⟨C, hC, hfin, rfl⟩
    · exact ⟨0, Set.mem_insert _ _, le_rfl⟩
    · exact ⟨_, Set.mem_insert_of_mem _ ⟨C, hC, hfin, rfl⟩,
        e1 _ _ _ _ (norm_nonneg _) measureReal_nonneg hp hle⟩
  have i2 : ∀ (f : α → ℝ) (h1 h2 : ℝ), 0 < h1 → h1 ≤ h2 →
      ∀ x ∈ scores μ tests f h1, ∃ y ∈ scores μ tests f h2, h1 * x ≤ h2 * y := by
    intro f h1 h2 hp hle x hx
    rcases hx with rfl | ⟨C, hC, hfin, rfl⟩
    · exact ⟨0, Set.mem_insert _ _, by simp⟩
    · exact ⟨_, Set.mem_insert_of_mem _ ⟨C, hC, hfin, rfl⟩,
        e2 _ _ _ _ (norm_nonneg _) measureReal_nonneg hp hle⟩
  have supK : ∀ (f : α → ℝ) (h1 h2 : ℝ), 0 < h1 → h1 ≤ h2 →
      sSup (scores μ tests f h2) ≤ sSup (scores μ tests f h1) ∧
        h1 * sSup (scores μ tests f h1) ≤ h2 * sSup (scores μ tests f h2) := by
    intro f h1 h2 hp hle
    have h2p : 0 < h2 := lt_of_lt_of_le hp hle
    have ne1 : (scores μ tests f h1).Nonempty := ⟨0, Set.mem_insert _ _⟩
    have ne2 : (scores μ tests f h2).Nonempty := ⟨0, Set.mem_insert _ _⟩
    by_cases hb : BddAbove (scores μ tests f h2)
    · obtain ⟨B, hB⟩ := hb
      have hb1 : BddAbove (scores μ tests f h1) := ⟨h2 * B / h1, fun x hx => by
        obtain ⟨y, hy, hxy⟩ := i2 f h1 h2 hp hle x hx
        rw [le_div_iff₀ hp]
        have := mul_le_mul_of_nonneg_left (hB hy) h2p.le
        linarith⟩
      refine ⟨csSup_le ne2 fun y hy => ?_, ?_⟩
      · obtain ⟨x, hx, hyx⟩ := i1 f h1 h2 hp hle y hy
        exact hyx.trans (le_csSup hb1 hx)
      · have hs : sSup (scores μ tests f h1) ≤ h2 * sSup (scores μ tests f h2) / h1 :=
          csSup_le ne1 fun x hx => by
            obtain ⟨y, hy, hxy⟩ := i2 f h1 h2 hp hle x hx
            rw [le_div_iff₀ hp]
            have := mul_le_mul_of_nonneg_left (le_csSup ⟨B, hB⟩ hy) h2p.le
            linarith
        rw [le_div_iff₀ hp] at hs
        linarith
    · have hb1 : ¬ BddAbove (scores μ tests f h1) := fun ⟨B, hB⟩ => hb ⟨B, fun y hy => by
        obtain ⟨x, hx, hyx⟩ := i1 f h1 h2 hp hle y hy
        exact hyx.trans (hB hx)⟩
      rw [Real.sSup_of_not_bddAbove hb, Real.sSup_of_not_bddAbove hb1]
      simp
  have r_nonneg : ∀ h : ℝ, 0 < h → ∀ r ∈ ratios μ tests m h, 0 ≤ r := by
    intro h hh r hr
    rcases hr with rfl | ⟨p, -, q, -, hL, rfl⟩
    · exact zero_le_one
    · exact div_nonneg (Real.sSup_nonneg (sc_nonneg _ h hh)) hL.le
  have bdd : ∀ h : ℝ, 0 < h → BddBelow (ratios μ tests m h) := fun h hh => ⟨0, r_nonneg h hh⟩
  have one_mem : ∀ h : ℝ, (1 : ℝ) ∈ ratios μ tests m h := fun h => Set.mem_insert _ _
  have k_le_one : ∀ h : ℝ, 0 < h → κ h ≤ 1 := fun h hh => csInf_le (bdd h hh) (one_mem h)
  have K : ∀ h1 h2 : ℝ, 0 < h1 → h1 ≤ h2 → κ h2 ≤ κ h1 ∧ h1 * κ h1 ≤ h2 * κ h2 := by
    intro h1 h2 h1p hle
    have h2p : 0 < h2 := lt_of_lt_of_le h1p hle
    constructor
    · show sInf (ratios μ tests m h2) ≤ sInf (ratios μ tests m h1)
      refine le_csInf ⟨1, one_mem h1⟩ fun r hr => ?_
      rcases hr with rfl | ⟨p, hp', q, hq', hL, rfl⟩
      · exact k_le_one h2 h2p
      · have hk : sInf (ratios μ tests m h2) ≤
            sSup (scores μ tests (p.val - q.val) h2) / lpNorm (p.val - q.val) ∞ μ :=
          csInf_le (bdd h2 h2p) (Set.mem_insert_of_mem _ ⟨p, hp', q, hq', hL, rfl⟩)
        exact hk.trans (div_le_div_of_nonneg_right (supK _ h1 h2 h1p hle).1 hL.le)
    · have key : h1 * κ h1 / h2 ≤ κ h2 := by
        show h1 * κ h1 / h2 ≤ sInf (ratios μ tests m h2)
        refine le_csInf ⟨1, one_mem h2⟩ fun r hr => ?_
        rcases hr with rfl | ⟨p, hp', q, hq', hL, rfl⟩
        · rw [div_le_one h2p]
          have := mul_le_mul_of_nonneg_left (k_le_one h1 h1p) h1p.le
          linarith
        · have hk : κ h1 ≤
              sSup (scores μ tests (p.val - q.val) h1) / lpNorm (p.val - q.val) ∞ μ :=
            csInf_le (bdd h1 h1p) (Set.mem_insert_of_mem _ ⟨p, hp', q, hq', hL, rfl⟩)
          rw [le_div_iff₀ hL] at hk
          rw [div_le_div_iff₀ h2p hL]
          have := (supK (p.val - q.val) h1 h2 h1p hle).2
          have := mul_le_mul_of_nonneg_left hk h1p.le
          linarith
      rw [div_le_iff₀ h2p] at key
      linarith
  have key2 : ∀ a b : ℝ, 0 < a → a ≤ b → |κ a - κ b| ≤ |1 - a / b| * κ a := by
    intro a b ha hab
    have hb : 0 < b := lt_of_lt_of_le ha hab
    obtain ⟨k1, k2⟩ := K a b ha hab
    have hab' : a / b ≤ 1 := (div_le_one hb).2 hab
    rw [abs_of_nonneg (sub_nonneg.2 k1), abs_of_nonneg (sub_nonneg.2 hab')]
    have h3 : a / b * κ a ≤ κ b := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hb]
      linarith
    have h4 : (1 - a / b) * κ a = κ a - a / b * κ a := by ring
    linarith
  have Bd : ∀ x y : ℝ, 0 < x → 0 < y → |κ x - κ y| ≤ |x - y| / y := by
    intro x y hx hy
    rcases le_total x y with hxy | hyx
    · have h := key2 x y hx hxy
      have e : |1 - x / y| = |x - y| / y := by
        rw [one_sub_div hy.ne', abs_div, abs_of_pos hy, abs_sub_comm]
      rw [e] at h
      calc |κ x - κ y| ≤ |x - y| / y * κ x := h
        _ ≤ |x - y| / y * 1 :=
          mul_le_mul_of_nonneg_left (k_le_one x hx) (div_nonneg (abs_nonneg _) hy.le)
        _ = |x - y| / y := mul_one _
    · have h := key2 y x hy hyx
      have e : |1 - y / x| = |x - y| / x := by
        rw [one_sub_div hx.ne', abs_div, abs_of_pos hx]
      rw [e, abs_sub_comm] at h
      calc |κ x - κ y| ≤ |x - y| / x * κ y := h
        _ ≤ |x - y| / x * 1 :=
          mul_le_mul_of_nonneg_left (k_le_one y hy) (div_nonneg (abs_nonneg _) hx.le)
        _ = |x - y| / x := mul_one _
        _ ≤ |x - y| / y := div_le_div_of_nonneg_left (abs_nonneg _) hy hyx
  refine ⟨fun a ha b _ hab => (K a b ha hab).1, ?_, ?_, ?_⟩
  · intro h0 hh0 hk0 h hh
    rcases le_total h h0 with hle | hle
    · exact lt_of_lt_of_le hk0 (K h h0 hh hle).1
    · have := (K h0 h hh0 hle).2
      nlinarith [mul_pos hh0 hk0]
  · rw [Metric.continuousOn_iff]
    intro b hb ε hε
    refine ⟨ε * b, mul_pos hε hb, fun a ha hab => ?_⟩
    rw [Real.dist_eq] at hab ⊢
    calc |κ a - κ b| ≤ |a - b| / b := Bd a b ha hb
      _ < ε := by rw [div_lt_iff₀ hb]; exact hab
  · intro h1 hh1 h2 hh2
    rcases le_total h1 h2 with hle | hle
    · rw [min_eq_left hle, max_eq_right hle]
      exact key2 h1 h2 hh1 hle
    · rw [min_eq_right hle, max_eq_left hle, abs_sub_comm]
      exact key2 h2 h1 hh2 hle
