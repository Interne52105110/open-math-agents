import OMAStatements.S_mo_384311
import Mathlib

/-!
Write `Eᵢ = axis i`. They satisfy `Eᵢ² = -1` and anticommute. Unit vectors lie in the pin group,
so products of two of them lie in the spin group, and spin elements are nonzero.
(1) Two lifts of the same frames differ by a sign that is locally constant (closed sets tested by
linear functionals), hence constant on the connected interval.
(2) Right multiplication by `E₀E₁` is invertible and flips the adaptation sign.
(3) For `n > 0`, multiply by the loop `cos(πt) + sin(πt) E₁E₂`, which commutes with `E₀` and goes
from `1` to `-1`.
(4) For `n = 0`, an even element is `p + q E₀E₁`; adaptation forces it onto a line, so the
nonvanishing continuous coefficient cannot change sign and every adapted loop closes.
-/

open OMA.S_mo_384311 CliffordAlgebra in
theorem OMA.solution : type_of% @OMA.S_mo_384311.main := by
  intro n a
  -- the quadratic form
  have hQ : ∀ v : Fin (n + 2) → ℝ, euclideanForm (n + 2) v = -∑ i, v i * v i := by
    intro v
    simp only [euclideanForm, neg_apply, sum_apply, QuadraticMap.proj_apply]
  have hterm : ∀ i j : Fin (n + 2), (Pi.single i 1 : Fin (n + 2) → ℝ) j *
      (Pi.single i 1 : Fin (n + 2) → ℝ) j = (Pi.single i 1 : Fin (n + 2) → ℝ) j := by
    intro i j
    by_cases h : j = i
    · subst h
      rw [Pi.single_eq_same, one_mul]
    · rw [Pi.single_eq_of_ne h, zero_mul]
  have hsum1 : ∀ i : Fin (n + 2), ∑ j, (Pi.single i 1 : Fin (n + 2) → ℝ) j *
      (Pi.single i 1 : Fin (n + 2) → ℝ) j = 1 := by
    intro i
    simp only [hterm, Fintype.sum_pi_single']
  have hsum0 : ∀ i j : Fin (n + 2), i ≠ j →
      ∑ k, (Pi.single i 1 : Fin (n + 2) → ℝ) k * (Pi.single j 1 : Fin (n + 2) → ℝ) k = 0 := by
    intro i j hij
    apply Finset.sum_eq_zero
    intro k _
    by_cases hk : k = i
    · subst hk
      rw [Pi.single_eq_of_ne hij, mul_zero]
    · rw [Pi.single_eq_of_ne hk, zero_mul]
  have hpol : ∀ u v : Fin (n + 2) → ℝ,
      QuadraticMap.polar (euclideanForm (n + 2)) u v = -2 * ∑ k, u k * v k := by
    intro u v
    have e : ∑ k, (u + v) k * (u + v) k =
        ∑ k, u k * u k + ∑ k, v k * v k + 2 * ∑ k, u k * v k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k _
      rw [Pi.add_apply]
      ring
    rw [QuadraticMap.polar, hQ, hQ, hQ, e]
    ring
  have hsq : ∀ i : Fin (n + 2), axis i * axis i = -1 := by
    intro i
    unfold axis
    rw [ι_sq_scalar, hQ, hsum1, map_neg, map_one]
  have hanti : ∀ i j : Fin (n + 2), i ≠ j → axis i * axis j = -(axis j * axis i) := by
    intro i j hij
    have e := ι_mul_ι_add_swap (Q := euclideanForm (n + 2)) (Pi.single i (1 : ℝ))
      (Pi.single j (1 : ℝ))
    rw [hpol, hsum0 i j hij, mul_zero, map_zero] at e
    exact eq_neg_of_add_eq_zero_left e
  have h10 : (1 : Fin (n + 2)) ≠ 0 := one_ne_zero
  have hE00' : ∀ x : Cl (n + 2), axis 0 * (axis 0 * x) = -x := fun x => by
    rw [← mul_assoc, hsq, neg_mul, one_mul]
  have hE10' : ∀ x : Cl (n + 2), axis 1 * (axis 0 * x) = -(axis 0 * (axis 1 * x)) := fun x => by
    rw [← mul_assoc, hanti 1 0 h10, neg_mul, mul_assoc]
  -- spin elements
  have hnz0 : ∀ x ∈ spinGroup (euclideanForm (n + 2)), x ≠ 0 := by
    intro x hx h
    have h1 := spinGroup.star_mul_self_of_mem hx
    rw [h, star_zero, zero_mul] at h1
    exact zero_ne_one h1
  have hne0 : ∀ x ∈ spinGroup (euclideanForm (n + 2)), x ≠ -x := by
    intro x hx h
    have h2 : (2 : ℝ) • x = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h]
      exact neg_add_cancel x
    rcases smul_eq_zero.mp h2 with h3 | h3
    · norm_num at h3
    · exact hnz0 x hx h3
  have hvec : ∀ u : Fin (n + 2) → ℝ, ι (euclideanForm (n + 2)) u * ι (euclideanForm (n + 2)) u = -1 →
      ι (euclideanForm (n + 2)) u ∈ pinGroup (euclideanForm (n + 2)) := by
    intro u hu
    refine pinGroup.mem_iff.mpr ⟨?_, ?_⟩
    · let U : (Cl (n + 2))ˣ := ⟨ι (euclideanForm (n + 2)) u, -ι (euclideanForm (n + 2)) u,
        by rw [mul_neg, hu, neg_neg], by rw [neg_mul, hu, neg_neg]⟩
      have hU : U ∈ lipschitzGroup (euclideanForm (n + 2)) := by
        unfold lipschitzGroup
        exact Subgroup.subset_closure (Set.mem_preimage.mpr (Set.mem_range.mpr ⟨u, rfl⟩))
      exact Submonoid.mem_map.mpr ⟨U, hU, rfl⟩
    · exact Unitary.mem_iff.mpr ⟨by rw [star_ι, neg_mul, hu, neg_neg],
        by rw [star_ι, mul_neg, hu, neg_neg]⟩
  have hspin2 : ∀ u v : Fin (n + 2) → ℝ,
      ι (euclideanForm (n + 2)) u * ι (euclideanForm (n + 2)) u = -1 →
      ι (euclideanForm (n + 2)) v * ι (euclideanForm (n + 2)) v = -1 →
      ι (euclideanForm (n + 2)) u * ι (euclideanForm (n + 2)) v ∈
        spinGroup (euclideanForm (n + 2)) := fun u v hu hv =>
    spinGroup.mem_iff.mpr ⟨mul_mem (hvec u hu) (hvec v hv), ι_mul_ι_mem_evenOdd_zero _ u v⟩
  -- functionals separate points
  have hsep : ∀ x y : Cl (n + 2), (∀ L : Module.Dual ℝ (Cl (n + 2)), L x = L y) → x = y :=
    fun x y h => sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℝ (x - y)).mp
      fun L => by rw [map_sub, h L, sub_self])
  -- the class only depends on the closing condition
  have hiffclass : ∀ f g : FrameLoop (n + 2),
      (g.lift 1 = (if a then -g.lift 0 else g.lift 0) ↔
        f.lift 1 = (if a then -f.lift 0 else f.lift 0)) →
      inducedClass a g = inducedClass a f := by
    intro f g h
    unfold inducedClass
    by_cases hf : f.lift 1 = (if a then -f.lift 0 else f.lift 0)
    · exact (if_pos (h.mpr hf)).trans (if_pos hf).symm
    · exact (if_neg (mt h.mp hf)).trans (if_neg hf).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- part 1
    intro f g hfg
    apply hiffclass g f
    have hA : IsClosed {t : unitInterval | g.lift t = f.lift t} := by
      have e : {t : unitInterval | g.lift t = f.lift t} =
          ⋂ L : Module.Dual ℝ (Cl (n + 2)), {t | L (g.lift t) = L (f.lift t)} := by
        ext t
        rw [Set.mem_iInter]
        exact ⟨fun h L => congrArg L (show g.lift t = f.lift t from h),
          fun h => (hsep _ _ h : g.lift t = f.lift t)⟩
      rw [e]
      exact isClosed_iInter fun L => isClosed_eq (g.continuous L) (f.continuous L)
    have hB : IsClosed {t : unitInterval | g.lift t = -f.lift t} := by
      have e : {t : unitInterval | g.lift t = -f.lift t} =
          ⋂ L : Module.Dual ℝ (Cl (n + 2)), {t | L (g.lift t) = -L (f.lift t)} := by
        ext t
        rw [Set.mem_iInter]
        exact ⟨fun h L => (show L (g.lift t) = -L (f.lift t) by
            rw [show g.lift t = -f.lift t from h, map_neg]),
          fun h => (hsep _ _ (fun L => by rw [map_neg]; exact h L) : g.lift t = -f.lift t)⟩
      rw [e]
      exact isClosed_iInter fun L => isClosed_eq (g.continuous L) (f.continuous L).neg
    have hAB : {t : unitInterval | g.lift t = f.lift t}ᶜ = {t | g.lift t = -f.lift t} := by
      ext t
      constructor
      · intro h
        rcases hfg t with h' | h'
        · exact absurd h' h
        · exact h'
      · intro h h'
        exact hne0 _ (f.spin t) ((show g.lift t = f.lift t from h').symm.trans h)
    have hcl : IsClopen {t : unitInterval | g.lift t = f.lift t} :=
      ⟨hA, isClosed_compl_iff.mp (by rw [hAB]; exact hB)⟩
    have hall : (∀ t, g.lift t = f.lift t) ∨ (∀ t, g.lift t = -f.lift t) := by
      rcases isClopen_iff.mp hcl with h | h
      · right
        intro t
        have ht : t ∉ {t : unitInterval | g.lift t = f.lift t} := by
          rw [h]
          exact Set.notMem_empty t
        rcases hfg t with h1 | h1
        · exact absurd h1 ht
        · exact h1
      · left
        intro t
        have ht : t ∈ {t : unitInterval | g.lift t = f.lift t} := by
          rw [h]
          exact Set.mem_univ t
        exact ht
    rcases hall with hall | hall
    · rw [hall 1, hall 0]
    · rw [hall 1, hall 0]
      cases a
      · show f.lift 1 = f.lift 0 ↔ -f.lift 1 = -f.lift 0
        exact neg_inj.symm
      · show f.lift 1 = -f.lift 0 ↔ -f.lift 1 = -(-f.lift 0)
        exact neg_inj.symm
  · -- part 2
    intro rev f hf
    have hr : tangentReflection n ∈ spinGroup (euclideanForm (n + 2)) :=
      hspin2 _ _ (hsq 0) (hsq 1)
    have hrr : tangentReflection n * (axis 1 * axis 0) = 1 := by
      unfold tangentReflection
      rw [mul_assoc, ← mul_assoc (axis 1) (axis 1), hsq 1, neg_mul, one_mul, mul_neg, hsq 0,
        neg_neg]
    have hcancel : ∀ x y : Cl (n + 2), x * tangentReflection n = y * tangentReflection n ↔ x = y :=
      fun x y => ⟨fun h => by
        have h' := congrArg (· * (axis 1 * axis 0)) h
        simp only [mul_assoc, hrr, mul_one] at h'
        exact h', fun h => by rw [h]⟩
    refine ⟨⟨fun t => f.lift t * tangentReflection n, fun t => mul_mem (f.spin t) hr,
      fun L => f.continuous (L ∘ₗ LinearMap.mulRight ℝ (tangentReflection n)), ?_⟩,
      fun t => rfl, ?_, ?_⟩
    · rcases f.closes with h | h
      · left
        show f.lift 1 * tangentReflection n = f.lift 0 * tangentReflection n
        rw [h]
      · right
        show f.lift 1 * tangentReflection n = -(f.lift 0 * tangentReflection n)
        rw [h, neg_mul]
    · cases rev
      · intro t
        have h' : f.lift t * axis 0 = axis 0 * f.lift t := hf t
        have hc : ∀ x : Cl (n + 2), axis 0 * (f.lift t * x) = f.lift t * (axis 0 * x) := by
          intro x
          rw [← mul_assoc, ← h', mul_assoc]
        show f.lift t * (axis 0 * axis 1) * axis 0 = -axis 0 * (f.lift t * (axis 0 * axis 1))
        simp only [mul_assoc, hanti 1 0 h10, mul_neg, neg_mul, hE00', neg_neg, hc]
      · intro t
        have h' : f.lift t * axis 0 = -axis 0 * f.lift t := hf t
        have h2 : axis 0 * f.lift t = -(f.lift t * axis 0) := by rw [h', neg_mul, neg_neg]
        have hc : ∀ x : Cl (n + 2), axis 0 * (f.lift t * x) = -(f.lift t * (axis 0 * x)) := by
          intro x
          rw [← mul_assoc, h2, neg_mul, mul_assoc]
        show f.lift t * (axis 0 * axis 1) * axis 0 = axis 0 * (f.lift t * (axis 0 * axis 1))
        simp only [mul_assoc, hanti 1 0 h10, mul_neg, hE00', neg_neg, hc]
    · apply hiffclass f
      cases a
      · show f.lift 1 * tangentReflection n = f.lift 0 * tangentReflection n ↔
          f.lift 1 = f.lift 0
        exact hcancel _ _
      · show f.lift 1 * tangentReflection n = -(f.lift 0 * tangentReflection n) ↔
          f.lift 1 = -f.lift 0
        rw [← neg_mul]
        exact hcancel _ _
  · -- part 3
    intro hn rev f hf
    obtain ⟨i2, h20, h21⟩ : ∃ i : Fin (n + 2), i ≠ 0 ∧ i ≠ 1 :=
      ⟨⟨2, by omega⟩, by simp [Fin.ext_iff], by simp [Fin.ext_iff]⟩
    have hcspin : ∀ θ : ℝ, Real.cos θ • (1 : Cl (n + 2)) + Real.sin θ • (axis 1 * axis i2) ∈
        spinGroup (euclideanForm (n + 2)) := by
      intro θ
      have hw : ι (euclideanForm (n + 2))
          (-(Real.cos θ • Pi.single 1 (1 : ℝ) + Real.sin θ • Pi.single i2 (1 : ℝ))) =
          -(Real.cos θ • axis 1 + Real.sin θ • axis i2) := by
        rw [map_neg, map_add, map_smul, map_smul]
        rfl
      have hww : ι (euclideanForm (n + 2))
          (-(Real.cos θ • Pi.single 1 (1 : ℝ) + Real.sin θ • Pi.single i2 (1 : ℝ))) *
          ι (euclideanForm (n + 2))
          (-(Real.cos θ • Pi.single 1 (1 : ℝ) + Real.sin θ • Pi.single i2 (1 : ℝ))) = -1 := by
        rw [hw]
        refine Eq.trans (b := (Real.cos θ ^ 2 + Real.sin θ ^ 2) • (-1 : Cl (n + 2))) ?_ ?_
        · simp only [neg_mul_neg, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hsq,
            hanti i2 1 h21]
          module
        · rw [Real.cos_sq_add_sin_sq, one_smul]
      have hceq : Real.cos θ • (1 : Cl (n + 2)) + Real.sin θ • (axis 1 * axis i2) =
          ι (euclideanForm (n + 2))
            (-(Real.cos θ • Pi.single 1 (1 : ℝ) + Real.sin θ • Pi.single i2 (1 : ℝ))) *
          ι (euclideanForm (n + 2)) (Pi.single 1 (1 : ℝ)) := by
        rw [hw]
        show _ = -(Real.cos θ • axis 1 + Real.sin θ • axis i2) * axis 1
        simp only [neg_mul, add_mul, smul_mul_assoc, hsq, hanti i2 1 h21]
        module
      rw [hceq]
      exact hspin2 _ _ hww (hsq 1)
    have hcE0 : ∀ θ : ℝ, (Real.cos θ • (1 : Cl (n + 2)) + Real.sin θ • (axis 1 * axis i2)) *
        axis 0 = axis 0 * (Real.cos θ • (1 : Cl (n + 2)) + Real.sin θ • (axis 1 * axis i2)) := by
      intro θ
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc,
        hanti i2 0 h20, mul_neg, hE10', neg_neg]
    have hc1 : Real.cos (Real.pi * ((1 : unitInterval) : ℝ)) • (1 : Cl (n + 2)) +
        Real.sin (Real.pi * ((1 : unitInterval) : ℝ)) • (axis 1 * axis i2) = -1 := by
      simp
    have hc0 : Real.cos (Real.pi * ((0 : unitInterval) : ℝ)) • (1 : Cl (n + 2)) +
        Real.sin (Real.pi * ((0 : unitInterval) : ℝ)) • (axis 1 * axis i2) = 1 := by
      simp
    obtain ⟨g, hgdef⟩ : ∃ g : FrameLoop (n + 2), ∀ t, g.lift t =
        f.lift t * (Real.cos (Real.pi * t) • (1 : Cl (n + 2)) +
          Real.sin (Real.pi * t) • (axis 1 * axis i2)) := by
      refine ⟨⟨fun t => f.lift t * (Real.cos (Real.pi * t) • (1 : Cl (n + 2)) +
          Real.sin (Real.pi * t) • (axis 1 * axis i2)),
        fun t => mul_mem (f.spin t) (hcspin _), ?_, ?_⟩, fun t => rfl⟩
      · intro L
        have h1 := f.continuous L
        have h2 := f.continuous (L ∘ₗ LinearMap.mulRight ℝ (axis 1 * axis i2))
        have hc : Continuous fun t : unitInterval => Real.cos (Real.pi * t) := by fun_prop
        have hs : Continuous fun t : unitInterval => Real.sin (Real.pi * t) := by fun_prop
        have e : (fun t : unitInterval => L (f.lift t *
            (Real.cos (Real.pi * t) • (1 : Cl (n + 2)) +
            Real.sin (Real.pi * t) • (axis 1 * axis i2)))) =
            fun t : unitInterval => Real.cos (Real.pi * t) * L (f.lift t) +
              Real.sin (Real.pi * t) *
                (L ∘ₗ LinearMap.mulRight ℝ (axis 1 * axis i2)) (f.lift t) := by
          funext t
          rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, map_add, map_smul, map_smul,
            smul_eq_mul, smul_eq_mul, LinearMap.comp_apply, LinearMap.mulRight_apply]
        exact (congrArg Continuous e).mpr ((hc.mul h1).add (hs.mul h2))
      · show f.lift 1 * (Real.cos (Real.pi * ((1 : unitInterval) : ℝ)) • (1 : Cl (n + 2)) +
            Real.sin (Real.pi * ((1 : unitInterval) : ℝ)) • (axis 1 * axis i2)) =
            f.lift 0 * (Real.cos (Real.pi * ((0 : unitInterval) : ℝ)) • (1 : Cl (n + 2)) +
            Real.sin (Real.pi * ((0 : unitInterval) : ℝ)) • (axis 1 * axis i2)) ∨
            f.lift 1 * (Real.cos (Real.pi * ((1 : unitInterval) : ℝ)) • (1 : Cl (n + 2)) +
            Real.sin (Real.pi * ((1 : unitInterval) : ℝ)) • (axis 1 * axis i2)) =
            -(f.lift 0 * (Real.cos (Real.pi * ((0 : unitInterval) : ℝ)) • (1 : Cl (n + 2)) +
            Real.sin (Real.pi * ((0 : unitInterval) : ℝ)) • (axis 1 * axis i2)))
        rw [hc1, hc0, mul_neg, mul_one, mul_one]
        rcases f.closes with h | h
        · right
          rw [h]
        · left
          rw [h, neg_neg]
    have hg1 : g.lift 1 = -f.lift 1 := by rw [hgdef, hc1, mul_neg, mul_one]
    have hg0 : g.lift 0 = f.lift 0 := by rw [hgdef, hc0, mul_one]
    refine ⟨g, ?_, ?_⟩
    · intro t
      rw [hgdef, mul_assoc, hcE0, ← mul_assoc, hf t, mul_assoc]
    · unfold inducedClass
      rw [hg1, hg0]
      have hf1 : f.lift 1 ≠ -f.lift 1 := hne0 _ (f.spin 1)
      have hS : (if a then -f.lift 0 else f.lift 0) = f.lift 0 ∨
          (if a then -f.lift 0 else f.lift 0) = -f.lift 0 := by
        cases a
        · exact Or.inl rfl
        · exact Or.inr rfl
      generalize (if a then -f.lift 0 else f.lift 0) = S at hS ⊢
      by_cases h1 : f.lift 1 = S
      · have h2 : ¬ (-f.lift 1 = S) := fun h2 => hf1 (h1.trans h2.symm)
        rw [if_pos h1, if_neg h2]
        exact zero_ne_one
      · have h2 : -f.lift 1 = S := by
          rcases f.closes with h | h
          · rcases hS with s | s
            · exact absurd (h.trans s.symm) h1
            · rw [h, s]
          · rcases hS with s | s
            · rw [h, neg_neg, s]
            · exact absurd (h.trans s.symm) h1
        rw [if_neg h1, if_pos h2]
        exact one_ne_zero
  · -- part 4
    intro hn rev f g hf hg
    subst hn
    have hιd : ∀ m : Fin (0 + 2) → ℝ, ι (euclideanForm (0 + 2)) m = m 0 • axis 0 + m 1 • axis 1 := by
      intro m
      have e : m = m 0 • Pi.single 0 (1 : ℝ) + m 1 • Pi.single 1 (1 : ℝ) := by
        funext i
        fin_cases i <;> simp
      conv_lhs => rw [e]
      rw [map_add, map_smul, map_smul]
      rfl
    have hvv : ∀ m₁ m₂ : Fin (0 + 2) → ℝ, ι (euclideanForm (0 + 2)) m₁ * ι (euclideanForm (0 + 2)) m₂ =
        (-(m₁ 0 * m₂ 0 + m₁ 1 * m₂ 1)) • (1 : Cl (0 + 2)) +
          (m₁ 0 * m₂ 1 - m₁ 1 * m₂ 0) • (axis 0 * axis 1) := by
      intro m₁ m₂
      rw [hιd, hιd]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hsq, hanti 1 0 h10]
      module
    have hEE : axis 0 * axis 1 * (axis 0 * axis 1) = (-1 : Cl (0 + 2)) := by
      simp only [mul_assoc, hE10', hsq, mul_neg, mul_one, neg_neg]
    have heven : ∀ x ∈ evenOdd (euclideanForm (0 + 2)) 0,
        ∃ p q : ℝ, x = p • (1 : Cl (0 + 2)) + q • (axis 0 * axis 1) := by
      intro x hx
      induction x, hx using CliffordAlgebra.even_induction with
      | algebraMap r =>
        exact ⟨r, 0, by rw [Algebra.algebraMap_eq_smul_one, zero_smul, add_zero]⟩
      | add x y _ _ ihx ihy =>
        obtain ⟨p, q, rfl⟩ := ihx
        obtain ⟨p', q', rfl⟩ := ihy
        exact ⟨p + p', q + q', by module⟩
      | ι_mul_ι_mul m₁ m₂ x _ ih =>
        obtain ⟨p, q, rfl⟩ := ih
        refine ⟨-(m₁ 0 * m₂ 0 + m₁ 1 * m₂ 1) * p - (m₁ 0 * m₂ 1 - m₁ 1 * m₂ 0) * q,
          -(m₁ 0 * m₂ 0 + m₁ 1 * m₂ 1) * q + (m₁ 0 * m₂ 1 - m₁ 1 * m₂ 0) * p, ?_⟩
        rw [hvv]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hEE]
        module
    have hE1ne : axis (1 : Fin (0 + 2)) ≠ 0 := by
      intro h
      have h' := hsq 1
      rw [h, zero_mul] at h'
      exact one_ne_zero (neg_eq_zero.mp h'.symm)
    have hE0ne : axis (0 : Fin (0 + 2)) ≠ 0 := by
      intro h
      have h' := hsq 0
      rw [h, zero_mul] at h'
      exact one_ne_zero (neg_eq_zero.mp h'.symm)
    have hEne : axis (0 : Fin (0 + 2)) * axis 1 ≠ 0 := by
      intro h
      have h' := hEE
      rw [h, zero_mul] at h'
      exact one_ne_zero (neg_eq_zero.mp h'.symm)
    have hcoef : ∀ f : FrameLoop (0 + 2), Adapted rev f →
        ∃ w : Cl (0 + 2), w ≠ 0 ∧ ∀ t, ∃ c : ℝ, f.lift t = c • w := by
      intro f hf
      cases rev
      · refine ⟨1, one_ne_zero, fun t => ?_⟩
        obtain ⟨p, q, hpq⟩ := heven _ (spinGroup.mem_even (f.spin t))
        have hfa : f.lift t * axis 0 = axis 0 * f.lift t := hf t
        have key : f.lift t * axis 0 - axis 0 * f.lift t = (2 * q) • axis 1 := by
          rw [hpq]
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc,
            hanti 1 0 h10, mul_neg, hE00']
          module
        have h2 : (2 * q) • axis (1 : Fin (0 + 2)) = 0 := by rw [← key, hfa, sub_self]
        rcases smul_eq_zero.mp h2 with h3 | h3
        · have hq : q = 0 := by linarith
          exact ⟨p, by rw [hpq, hq, zero_smul, add_zero]⟩
        · exact absurd h3 hE1ne
      · refine ⟨axis 0 * axis 1, hEne, fun t => ?_⟩
        obtain ⟨p, q, hpq⟩ := heven _ (spinGroup.mem_even (f.spin t))
        have hfa : f.lift t * axis 0 = -axis 0 * f.lift t := hf t
        have key : f.lift t * axis 0 + axis 0 * f.lift t = (2 * p) • axis 0 := by
          rw [hpq]
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc,
            hanti 1 0 h10, mul_neg, hE00']
          module
        have h2 : (2 * p) • axis (0 : Fin (0 + 2)) = 0 := by
          rw [← key, hfa, neg_mul, neg_add_cancel]
        rcases smul_eq_zero.mp h2 with h3 | h3
        · have hp : p = 0 := by linarith
          exact ⟨q, by rw [hpq, hp, zero_smul, zero_add (q • (axis 0 * axis 1))]⟩
        · exact absurd h3 hE0ne
    have hnoflip : ∀ (f : FrameLoop (0 + 2)) (w : Cl (0 + 2)), w ≠ 0 →
        (∀ t, ∃ c : ℝ, f.lift t = c • w) → f.lift 1 ≠ -f.lift 0 := by
      intro f w hw hc h1
      obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℝ (Cl (0 + 2)), φ w ≠ 0 := by
        by_contra hcon
        exact hw ((Module.forall_dual_apply_eq_zero_iff ℝ w).mp fun φ => by
          by_contra hne
          exact hcon ⟨φ, hne⟩)
      have hcont := f.continuous φ
      have hnz : ∀ t, φ (f.lift t) ≠ 0 := by
        intro t
        obtain ⟨c, hc'⟩ := hc t
        rw [hc', map_smul, smul_eq_mul]
        refine mul_ne_zero ?_ hφ
        rintro rfl
        rw [zero_smul] at hc'
        exact hnz0 _ (f.spin t) hc'
      have h10' : φ (f.lift 1) = -φ (f.lift 0) := by rw [h1, map_neg]
      rcases lt_or_gt_of_ne (hnz 0) with hlt | hgt
      · have h1pos : 0 ≤ φ (f.lift 1) := by rw [h10']; linarith
        obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 hcont ⟨hlt.le, h1pos⟩
        exact hnz t ht
      · have h1neg : φ (f.lift 1) ≤ 0 := by rw [h10']; linarith
        obtain ⟨t, ht⟩ := intermediate_value_univ 1 0 hcont ⟨h1neg, hgt.le⟩
        exact hnz t ht
    have hclose : ∀ f : FrameLoop (0 + 2), Adapted rev f → f.lift 1 = f.lift 0 := by
      intro f hf
      obtain ⟨w, hw, hc⟩ := hcoef f hf
      exact f.closes.resolve_right (hnoflip f w hw hc)
    have hf1 := hclose f hf
    have hg1 := hclose g hg
    apply hiffclass g f
    rw [hf1, hg1]
    cases a
    · exact iff_of_true rfl rfl
    · exact iff_of_false (hne0 _ (f.spin 0)) (hne0 _ (g.spin 0))
