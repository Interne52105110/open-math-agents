import OMAStatements.S_mo_416078
import Mathlib

/-!
Disproof. Take V the finitely supported functions from the integers to the complex numbers, graded
by the index. Any weight decomposition of the dual gives the sum-of-coordinates functional only
finitely many components, so the pairing identity on a basis vector of large weight turns into a
polynomial identity g z = 1 for all nonzero z with g 0 = 0, contradicting continuity at 0.
-/

open Topology Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416078.main) := by
  intro h
  let comp0 : (ℤ →₀ ℂ) →ₗ[ℂ] ℤ →₀ (ℤ →₀ ℂ) :=
    Finsupp.lsum ℂ (fun i : ℤ =>
      (Finsupp.lsingle i : (ℤ →₀ ℂ) →ₗ[ℂ] ℤ →₀ (ℤ →₀ ℂ)) ∘ₗ (Finsupp.lsingle i : ℂ →ₗ[ℂ] ℤ →₀ ℂ))
  have hsing : ∀ (i : ℤ) (c : ℂ), comp0 (Finsupp.single i c) =
      Finsupp.single i (Finsupp.single i c) := by
    intro i c
    simp [comp0]
  have hC1 : ∀ v i, comp0 v i = Finsupp.single i (v i) := by
    intro v i
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single j c =>
      rw [hsing]
      by_cases hji : j = i
      · subst hji
        simp
      · simp [hji]
  have htotal : ∀ v, (comp0 v).sum (fun _ w => w) = v := by
    intro v
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [map_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ha, hb]
    | single j c =>
      rw [hsing, Finsupp.sum_single_index rfl]
  have hproj : ∀ v i j, comp0 (comp0 v i) j = if j = i then comp0 v i else 0 := by
    intro v i j
    rw [hC1 v i, hC1]
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji]
  let D : OMA.S_mo_416078.Weights (ℤ →₀ ℂ) := ⟨comp0, htotal, hproj⟩
  obtain ⟨E, hE⟩ := h (ℤ →₀ ℂ) D
  let f : (ℤ →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ (fun _ : ℤ => (1 : ℂ))
  let c := E.comp f
  have hN : ∀ j ∈ c.support, (-j).toNat ≤ c.support.sup (fun j => (-j).toNat) :=
    fun j hj => Finset.le_sup (f := fun j : ℤ => (-j).toNat) hj
  let i : ℤ := ((c.support.sup (fun j => (-j).toNat) + 1 : ℕ) : ℤ)
  have hS : ∀ j ∈ c.support, 1 ≤ j + i := by
    intro j hj
    have := hN j hj
    simp only [i]
    omega
  let v : ℤ →₀ ℂ := Finsupp.single i 1
  have hfv : f v = 1 := by simp [f, v]
  have key : ∀ t : ℂˣ, (t : ℂ) ^ i * ∑ j ∈ c.support, (t : ℂ) ^ j * c j v = 1 := by
    intro t
    have h1 := hE t f v
    have hact : OMA.S_mo_416078.act D t v = ((t : ℂ) ^ i) • v := by
      simp only [OMA.S_mo_416078.act]
      show (comp0 (Finsupp.single i 1)).sum _ = _
      rw [hsing]
      exact Finsupp.sum_single_index (smul_zero _)
    rw [hact, hfv] at h1
    simpa [OMA.S_mo_416078.act, Finsupp.sum, LinearMap.sum_apply, c] using h1
  let g : ℂ → ℂ := fun z => ∑ j ∈ c.support, z ^ ((j + i).toNat) * c j v
  have hG1 : ∀ z : ℂ, z ≠ 0 → g z = 1 := by
    intro z hz
    rw [← key (Units.mk0 z hz), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Units.val_mk0, ← mul_assoc, ← zpow_add₀ hz, add_comm i j, ← zpow_natCast,
      Int.toNat_of_nonneg (by have := hS j hj; omega)]
  have hg : Continuous g := by fun_prop
  have h0 : g 0 = 0 := Finset.sum_eq_zero fun j hj => by
    rw [zero_pow (by have := hS j hj; omega), zero_mul]
  have h1 : Tendsto g (𝓝[≠] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun z hz => (hG1 z hz).symm)
  have h2 : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := (hg.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [h0] at h2
  exact one_ne_zero (tendsto_nhds_unique h1 h2)
