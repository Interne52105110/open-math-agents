import OMAStatements.S_mo_132401
import Mathlib

/-!
Part (2) uses the adjugate of the integer Gram matrix: if `B (ι x) ω = 0`, the lattice vector
`y' = ∑ cⱼ bⱼ` with `c = a ᵥ* adj Q` satisfies `q (det Q • x - y') (bᵢ) = 0`, hence `y'` is a
polarization vector orthogonal to `ω`, so `y' = 0` and `q x bᵢ = 0`. The other parts are
direct computations; (5) is a countable union of subsingletons indexed by the lattice.
-/

open OMA.S_mo_132401 in
theorem OMA.solution : type_of% @OMA.S_mo_132401.main := by
  intro L _ _ V _ _ ι q B r b u v ω _ hq hsymm hdet hω hpol hper hn
  obtain ⟨-, huu, hvv, huv, huω, hvω⟩ := hn
  have hpp : ∀ (x a c : V), periodPair B x a c = 0 ↔ B x a = 0 ∧ B x c = 0 := by
    intro x a c
    unfold periodPair
    rw [Complex.ext_iff]
    simp
  have hspan : ∀ y : V, (∀ i, B y (ι (b i)) = 0) → B y ω = 0 := by
    intro y hy
    have key : ∀ w ∈ Submodule.span ℝ (Set.range (fun i => ι (b i))), B y w = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        exact hy i
      | zero => exact map_zero _
      | add w₁ w₂ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
      | smul c w _ h => rw [map_smul, h, smul_zero]
    exact key ω hω
  have hpolmem : ∀ i, b i ∈ polarization b := fun i => Submodule.subset_span ⟨i, rfl⟩
  have part2 : ∀ x : L, B (ι x) ω = 0 ↔ ∀ m : L, m ∈ polarization b → q x m = 0 := by
    intro x
    constructor
    · intro hx
      obtain ⟨c, hc⟩ : ∃ c : Fin r → ℤ, c = Matrix.vecMul (fun i => q x (b i))
          (Matrix.of (fun i j => q (b i) (b j))).adjugate := ⟨_, rfl⟩
      obtain ⟨y', hy'⟩ : ∃ y' : L, y' = ∑ j, c j • b j := ⟨_, rfl⟩
      have hy'mem : y' ∈ polarization b := by
        rw [hy']
        exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hpolmem j))
      have hqy : ∀ i, q y' (b i) =
          (Matrix.of (fun i j => q (b i) (b j))).det * q x (b i) := by
        intro i
        have h1 : q y' (b i) = Matrix.vecMul c (Matrix.of (fun i j => q (b i) (b j))) i := by
          rw [hy']
          simp [Matrix.vecMul, dotProduct]
        rw [h1, hc, Matrix.vecMul_vecMul, Matrix.adjugate_mul, Matrix.vecMul_smul,
          Matrix.vecMul_one, Pi.smul_apply, smul_eq_mul]
      have hz : ∀ i, q ((Matrix.of (fun i j => q (b i) (b j))).det • x - y') (b i) = 0 := by
        intro i
        rw [map_sub, map_zsmul, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, hqy,
          smul_eq_mul, sub_self]
      have hB := hspan _ (fun i => by rw [hq, hz i, Int.cast_zero])
      simp [hx] at hB
      have hy0 : y' = 0 := hpol _ hy'mem hB
      have ha0 : ∀ i, q x (b i) = 0 := by
        intro i
        have := hqy i
        rw [hy0, map_zero, AddMonoidHom.zero_apply] at this
        exact (mul_eq_zero.mp this.symm).resolve_left hdet
      intro m hm
      have hm' : m ∈ Submodule.span ℤ (Set.range b) := hm
      clear hm
      induction hm' using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨i, rfl⟩ := hw
        exact ha0 i
      | zero => exact map_zero _
      | add w₁ w₂ _ _ h₁ h₂ => rw [map_add, h₁, h₂, add_zero]
      | smul n w _ h => rw [map_zsmul, h, smul_zero]
    · intro hm
      apply hspan
      intro i
      rw [hq, hm _ (hpolmem i), Int.cast_zero]
  have part1 : ∀ x : L, ∃ c : ℂ, ‖c‖ = 1 ∧ (c * periodPair B (ι x) u v).im = 0 := by
    intro x
    obtain ⟨z, hz⟩ : ∃ z, z = periodPair B (ι x) u v := ⟨_, rfl⟩
    rw [← hz]
    by_cases h0 : z = 0
    · exact ⟨1, by simp, by simp [h0]⟩
    · refine ⟨(starRingEnd ℂ) z / (‖z‖ : ℂ), ?_, ?_⟩
      · rw [norm_div, Complex.norm_conj, Complex.norm_real, norm_norm,
          div_self (norm_ne_zero_iff.mpr h0)]
      · rw [div_mul_eq_mul_div, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_div,
          Complex.ofReal_im]
  have hvu : B v u = 0 := (hsymm v u).trans huv
  have part4 : ∀ s : ℝ, B (phaseImag u v s) (phaseImag u v s) = B ω ω ∧
      B (phaseImag u v s) ω = 0 := by
    intro s
    have hpos : 0 < 1 + s ^ 2 := by positivity
    have hc2 : (Real.sqrt (1 + s ^ 2))⁻¹ * (Real.sqrt (1 + s ^ 2))⁻¹ * (1 + s ^ 2) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    unfold phaseImag
    simp only [map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, smul_eq_mul]
    rw [huv, hvu, huu, hvv, hvω, huω]
    constructor
    · linear_combination (B ω ω) * hc2
    · ring
  have part5 : ({s : ℝ | ∃ x : L, x ≠ 0 ∧
      periodPair B (ι x) (phaseImag u v s) ω = 0}).Countable := by
    have hsub : ∀ x : L,
        ({s : ℝ | x ≠ 0 ∧ periodPair B (ι x) (phaseImag u v s) ω = 0}).Subsingleton := by
      intro x s₁ hs₁ s₂ hs₂
      obtain ⟨hx, h₁⟩ := hs₁
      obtain ⟨-, h₂⟩ := hs₂
      rw [hpp] at h₁ h₂
      have key : ∀ s : ℝ, B (ι x) (phaseImag u v s) = 0 → B (ι x) v + s * B (ι x) u = 0 := by
        intro s hs
        unfold phaseImag at hs
        simp only [map_smul, map_add, smul_eq_mul, mul_eq_zero] at hs
        exact hs.resolve_left (inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne')
      have k1 := key s₁ h₁.1
      have k2 := key s₂ h₂.1
      have hu : B (ι x) u ≠ 0 := by
        intro hu0
        apply hx
        apply hpol x _ h₁.2
        rw [hper, hpp]
        rw [hu0, mul_zero, add_zero] at k1
        exact ⟨hu0, k1⟩
      exact mul_right_cancel₀ hu (by linear_combination k1 - k2)
    refine Set.Countable.mono (fun s hs => ?_)
      (Set.countable_iUnion (fun x : L => (hsub x).countable))
    obtain ⟨x, hx, h⟩ := hs
    exact Set.mem_iUnion.mpr ⟨x, show _ ∧ _ from ⟨hx, h⟩⟩
  refine ⟨part1, part2, ?_, part4, part5⟩
  intro η hη x hx
  rw [hpp] at hx
  by_contra hne
  exact hη x hne ((part2 x).mp hx.2) hx.1
