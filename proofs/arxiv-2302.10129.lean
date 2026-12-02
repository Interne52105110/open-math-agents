import OMAStatements.S_arxiv_2302_10129
import Mathlib

/-!
With t = m + 1 and d = δ w₁ w₂, d divides t w₁ iff δ w₂ divides t, and d divides t w₂ iff
δ w₁ divides t. For 0 < t < d both cannot hold (coprimality would give d ∣ t). Among
1, ..., d - 1 there are w₁ - 1 multiples of δ w₂ and w₂ - 1 multiples of δ w₁, so the
complement has d - 1 - (w₁ - 1) - (w₂ - 1) elements.
-/

open Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2302_10129.main := by
  intro δ w₁ w₂ hδ hw₁ hw₂ hc d
  have hd : d = δ * w₁ * w₂ := rfl
  clear_value d
  have e1 : ∀ t, d ∣ t * w₁ ↔ δ * w₂ ∣ t := by
    intro t
    rw [hd, show δ * w₁ * w₂ = δ * w₂ * w₁ by ring]
    exact mul_dvd_mul_iff_right hw₁.ne'
  have e2 : ∀ t, d ∣ t * w₂ ↔ δ * w₁ ∣ t := by
    intro t
    rw [hd]
    exact mul_dvd_mul_iff_right hw₂.ne'
  have hdisj : ∀ t, 0 < t → t < d → ¬ (δ * w₂ ∣ t ∧ δ * w₁ ∣ t) := by
    rintro t ht htd ⟨h2, h1⟩
    obtain ⟨s, rfl⟩ : δ ∣ t := dvd_trans (dvd_mul_right δ w₂) h2
    have h1' := (mul_dvd_mul_iff_left hδ.ne').mp h1
    have h2' := (mul_dvd_mul_iff_left hδ.ne').mp h2
    have h3 : d ∣ δ * s := by
      rw [hd, mul_assoc]
      exact mul_dvd_mul_left δ (hc.mul_dvd_of_dvd_of_dvd h1' h2')
    have := Nat.le_of_dvd ht h3
    omega
  have hdiv : ∀ a w, 0 < a → 0 < w → (a * w - 1) / a = w - 1 := by
    intro a w ha hw
    obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by omega⟩
    have hav : a * (v + 1) - 1 = (a - 1) + a * v := by
      rw [mul_add, mul_one]
      omega
    rw [hav, Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (by omega)]
    omega
  have hA : ((range (d - 1)).filter fun m ↦ d ∣ (m + 1) * w₁).card = w₁ - 1 := by
    rw [Finset.filter_congr (fun m _ ↦ e1 (m + 1)), Nat.card_multiples, hd,
      show δ * w₁ * w₂ = δ * w₂ * w₁ by ring]
    exact hdiv _ _ (by positivity) hw₁
  have hB : ((range (d - 1)).filter fun m ↦ d ∣ (m + 1) * w₂).card = w₂ - 1 := by
    rw [Finset.filter_congr (fun m _ ↦ e2 (m + 1)), Nat.card_multiples, hd]
    exact hdiv _ _ (by positivity) hw₂
  have hdisjF : Disjoint ((range (d - 1)).filter fun m ↦ d ∣ (m + 1) * w₁)
      ((range (d - 1)).filter fun m ↦ d ∣ (m + 1) * w₂) := by
    refine Finset.disjoint_filter.mpr fun m hm h1 h2 ↦ ?_
    rw [Finset.mem_range] at hm
    exact hdisj (m + 1) (by omega) (by omega) ⟨(e1 _).mp h1, (e2 _).mp h2⟩
  have hU := Finset.card_filter_add_card_filter_not (s := range (d - 1))
    (fun m ↦ d ∣ (m + 1) * w₁ ∨ d ∣ (m + 1) * w₂)
  rw [Finset.filter_or, Finset.card_union_of_disjoint hdisjF, hA, hB, Finset.card_range] at hU
  have hS : ((range (d - 1)).filter fun m ↦ ¬(d ∣ (m + 1) * w₁) ∧ ¬(d ∣ (m + 1) * w₂)) =
      (range (d - 1)).filter fun m ↦ ¬(d ∣ (m + 1) * w₁ ∨ d ∣ (m + 1) * w₂) :=
    Finset.filter_congr fun _ _ ↦ not_or.symm
  rw [hS]
  omega
