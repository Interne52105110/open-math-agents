import OMAStatements.S_mo_417689
import Mathlib

/-!
Counterexample for a given C > 0: n = 2, p = (3/4, 1/4), x = (1 - η, η) with
η = exp (-M) / 4 and M = 1 + 4 log (2 max C 1). The divergence is at least log (2 max C 1),
so C exp (-D) ≤ 1/2, while any set of p-mass at least 1/2 contains index 0, whose x-mass
is at least 3/4.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_417689.main) := by
  rintro ⟨C, hC, h⟩
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = max C 1 := ⟨_, rfl⟩
  have hC'1 : 1 ≤ C' := hC' ▸ le_max_right C 1
  have hCC' : C ≤ C' := hC' ▸ le_max_left C 1
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.log (2 * C') := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := hL ▸ Real.log_nonneg (by linarith)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + 4 * L := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (-M) := ⟨_, rfl⟩
  have hE0 : 0 < E := hE ▸ Real.exp_pos _
  have hE1 : E ≤ 1 := hE ▸ Real.exp_le_one_iff.mpr (by linarith)
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = E / 4 := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 / 4 := by rw [hη]; linarith
  have hx : ∀ i, 0 < (![1 - η, η] : Fin 2 → ℝ) i :=
    Fin.forall_fin_two.mpr ⟨show 0 < 1 - η by linarith, show 0 < η from hη0⟩
  have hp : ∀ i, 0 < (![3 / 4, 1 / 4] : Fin 2 → ℝ) i :=
    Fin.forall_fin_two.mpr ⟨show (0 : ℝ) < 3 / 4 by norm_num, show (0 : ℝ) < 1 / 4 by norm_num⟩
  have hsx : (∑ i, (![1 - η, η] : Fin 2 → ℝ) i) = 1 := by
    rw [Fin.sum_univ_two]
    show (1 - η) + η = 1
    ring
  have hsp : (∑ i, (![3 / 4, 1 / 4] : Fin 2 → ℝ) i) = 1 := by
    rw [Fin.sum_univ_two]
    show (3 / 4 : ℝ) + 1 / 4 = 1
    norm_num
  obtain ⟨s, hs1, hs2⟩ := h 2 ![1 - η, η] ![3 / 4, 1 / 4] hx hp hsx hsp
  -- the divergence
  have hD : (∑ i, (![3 / 4, 1 / 4] : Fin 2 → ℝ) i *
      Real.log ((![3 / 4, 1 / 4] : Fin 2 → ℝ) i / (![1 - η, η] : Fin 2 → ℝ) i)) =
      3 / 4 * Real.log ((3 / 4) / (1 - η)) + 1 / 4 * Real.log ((1 / 4) / η) := by
    rw [Fin.sum_univ_two]
    rfl
  have h2 : (1 / 4 : ℝ) / η = Real.exp M := by
    rw [div_eq_iff hη0.ne', hη, hE, Real.exp_neg]
    linear_combination (-1 / 4 : ℝ) * (mul_inv_cancel₀ (Real.exp_pos M).ne')
  have h2' : Real.log ((1 / 4) / η) = M := by rw [h2, Real.log_exp]
  have h1a : (3 / 4 : ℝ) ≤ (3 / 4) / (1 - η) :=
    (le_div_iff₀ (by linarith)).mpr (by linarith)
  have h1b : Real.log (3 / 4) ≤ Real.log ((3 / 4) / (1 - η)) :=
    Real.log_le_log (by norm_num) h1a
  have h1c : 1 - (3 / 4 : ℝ)⁻¹ ≤ Real.log (3 / 4) := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have h1d : (3 / 4 : ℝ)⁻¹ = 4 / 3 := by norm_num
  obtain ⟨D, hDdef⟩ : ∃ D : ℝ,
      D = 3 / 4 * Real.log ((3 / 4) / (1 - η)) + 1 / 4 * Real.log ((1 / 4) / η) := ⟨_, rfl⟩
  have hDL : L ≤ D := by
    rw [hDdef, h2']
    linarith
  have heL : Real.exp (-L) * (2 * C') = 1 := by
    rw [hL, Real.exp_neg, Real.exp_log (by linarith)]
    exact inv_mul_cancel₀ (by linarith)
  have hexp : Real.exp (-D) ≤ Real.exp (-L) := Real.exp_le_exp.mpr (by linarith)
  have hk1 : C * Real.exp (-D) ≤ C * Real.exp (-L) := mul_le_mul_of_nonneg_left hexp hC.le
  have hk2 : C * Real.exp (-L) ≤ C' * Real.exp (-L) :=
    mul_le_mul_of_nonneg_right hCC' (Real.exp_pos _).le
  have key : C * Real.exp (-(∑ i, (![3 / 4, 1 / 4] : Fin 2 → ℝ) i *
      Real.log ((![3 / 4, 1 / 4] : Fin 2 → ℝ) i / (![1 - η, η] : Fin 2 → ℝ) i))) ≤ 1 / 2 := by
    rw [hD, ← hDdef]
    linarith
  have hup := hs2.trans key
  -- index 0 lies in s
  have h0 : (0 : Fin 2) ∈ s := by
    by_contra h0
    have hsub : s ⊆ ({1} : Finset (Fin 2)) := fun i =>
      (Fin.forall_fin_two (p := fun i => i ∈ s → i ∈ ({1} : Finset (Fin 2)))).mpr
        ⟨fun hi => absurd hi h0, fun _ => Finset.mem_singleton_self 1⟩ i
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => (hp i).le)
    rw [Finset.sum_singleton] at hle
    have hp1 : (![3 / 4, 1 / 4] : Fin 2 → ℝ) 1 = 1 / 4 := rfl
    linarith
  have hlow : (![1 - η, η] : Fin 2 → ℝ) 0 ≤ ∑ i ∈ s, (![1 - η, η] : Fin 2 → ℝ) i :=
    Finset.single_le_sum (fun i _ => (hx i).le) h0
  have hx0 : (![1 - η, η] : Fin 2 → ℝ) 0 = 1 - η := rfl
  linarith
