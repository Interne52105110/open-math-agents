import OMAStatements.S_mo_238147
import Mathlib

/-!
The coefficient is negative exactly at d = -1. If every mark had d = -1 the sum would be
-n, not 2g-2 > 0, so some mark lies outside s. Conversely put -1 on s, the balancing value
2g-2+|s| at a mark j outside s and 0 elsewhere.
-/

theorem OMA.solution : type_of% @OMA.S_mo_238147.main := by
  intro g n hg s hs
  have key : ∀ x : ℤ, OMA.S_mo_238147.coeff g x < 0 ↔ x = -1 := by
    intro x
    unfold OMA.S_mo_238147.coeff
    have hp : (0:ℤ) < 2^(2*g-3) := by positivity
    constructor
    · intro h
      have hx : x*(x+2) < 0 := by
        by_contra hc
        rw [not_lt] at hc
        exact absurd h (not_lt.mpr (mul_nonneg hp.le hc))
      have h1 : -2 < x := by nlinarith
      have h2 : x < 0 := by nlinarith
      omega
    · rintro rfl
      nlinarith [hp]
  constructor
  · rintro ⟨d, hsum, -, -, -, hd⟩
    by_contra hall
    rw [not_exists] at hall
    have h1 : ∀ i, d i = -1 := fun i => (key _).mp ((hd i).mpr (not_not.mp (hall i)))
    rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hsum
    omega
  · rintro ⟨j, hj⟩
    obtain ⟨d, hd⟩ : ∃ d : Fin n → ℤ, d = fun i =>
        (if i ∈ s then (-1:ℤ) else 0) + (if i = j then 2*(g:ℤ)-2 + (s.card:ℤ) else 0) :=
      ⟨_, rfl⟩
    have hds : ∀ i ∈ s, d i = -1 := by
      intro i hi
      have hij : i ≠ j := fun h => hj (h ▸ hi)
      rw [hd]
      dsimp only
      rw [if_pos hi, if_neg hij, add_zero]
    have hdj : d j = 2*(g:ℤ)-2 + (s.card:ℤ) := by
      rw [hd]
      dsimp only
      rw [if_neg hj, if_pos rfl, zero_add]
    have hdo : ∀ i, i ∉ s → i ≠ j → d i = 0 := by
      intro i hi hij
      rw [hd]
      dsimp only
      rw [if_neg hi, if_neg hij, add_zero]
    have hsum : (∑ i, d i) = 2*(g:ℤ)-2 := by
      rw [hd, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
        nsmul_eq_mul, Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]
      ring
    obtain ⟨i0, hi0⟩ := hs
    refine ⟨d, hsum, by rw [hsum]; ring, ⟨i0, hds i0 hi0⟩, ?_, ?_⟩
    · intro h
      have h2 := h i0
      rw [hds i0 hi0] at h2
      omega
    · intro i
      rw [key]
      by_cases hi : i ∈ s
      · exact iff_of_true (hds i hi) hi
      · refine iff_of_false ?_ hi
        by_cases hij : i = j
        · rw [hij, hdj]
          omega
        · rw [hdo i hi hij]
          omega
