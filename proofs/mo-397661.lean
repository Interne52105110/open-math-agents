import OMAStatements.S_mo_397661
import Mathlib

/-!
The second space is a Kähler surface. The identifications `(z, w) ↦ (±z + m, w + n)` are
holomorphic affine isometries of `ℂ²` for the sup distance, and two distinct points of one orbit
are at distance at least one. Hence the quotient map is open, injective on balls of radius
`1/2`, and its local inverses on these balls form a holomorphic atlas whose transition maps are
locally of the form `(z, w) ↦ (±z + m, w + n)`. The constant standard Kähler form
`Im(z̄₁ z₂) + Im(w̄₁ w₂)` is invariant under these maps. The quotient is Hausdorff because the
graph of the relation is closed, second countable because the quotient map is open, and
connected as a continuous image of `ℂ²`.
-/

open OMA.S_mo_397661 in
theorem OMA.solution : type_of% @OMA.S_mo_397661.main := by
  obtain ⟨π, hπ⟩ : ∃ π : Model → KleinBundle, π = Quotient.mk kleinSetoid := ⟨_, rfl⟩
  have hπc : Continuous π := by
    rw [hπ]
    exact continuous_quotient_mk'
  have hπs : Function.Surjective π := fun q => ⟨q.out, by rw [hπ]; exact Quotient.out_eq q⟩
  have hπq : Topology.IsQuotientMap π := by
    rw [hπ]
    exact isQuotientMap_quotient_mk'
  have hπeq : ∀ x y : Model, π x = π y ↔ ∃ m n : ℤ, y = move m n x := by
    intro x y
    rw [hπ]
    exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  have hs : ∀ n : ℤ, OMA.S_mo_397661.sign n = 1 ∨ OMA.S_mo_397661.sign n = -1 := by
    intro n
    rcases Int.even_or_odd n with h | h
    · left
      exact h.neg_one_zpow
    · right
      exact h.neg_one_zpow
  have hmcd : ∀ (m n : ℤ) (k : WithTop ℕ∞), ContDiff ℂ k (move m n) := by
    intro m n k
    show ContDiff ℂ k (fun x : Model => (OMA.S_mo_397661.sign n * x.1 + m, x.2 + n))
    fun_prop
  have hmc : ∀ m n : ℤ, Continuous (move m n) := fun m n => (hmcd m n 0).continuous
  have hopen : IsOpenMap π := by
    intro U hU
    have h : π ⁻¹' (π '' U) = ⋃ m : ℤ, ⋃ n : ℤ, move m n ⁻¹' U := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
      constructor
      · rintro ⟨y, hy, hxy⟩
        obtain ⟨m, n, rfl⟩ := (hπeq x y).mp hxy.symm
        exact ⟨m, n, hy⟩
      · rintro ⟨m, n, h⟩
        exact ⟨_, h, ((hπeq x _).mpr ⟨m, n, rfl⟩).symm⟩
    rw [← hπq.isOpen_preimage, h]
    exact isOpen_iUnion fun m => isOpen_iUnion fun n => hU.preimage (hmc m n)
  have hiso : ∀ (m n : ℤ) (x y : Model), dist (move m n x) (move m n y) = dist x y := by
    intro m n x y
    have hsn : ‖OMA.S_mo_397661.sign n‖ = 1 := by
      rcases hs n with h | h <;> rw [h] <;> simp
    have h1 : dist (OMA.S_mo_397661.sign n * x.1 + m) (OMA.S_mo_397661.sign n * y.1 + m) =
        dist x.1 y.1 := by
      rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← mul_sub, norm_mul, hsn, one_mul]
    have h2 : dist (x.2 + n) (y.2 + n) = dist x.2 y.2 := dist_add_right _ _ _
    rw [Prod.dist_eq, Prod.dist_eq]
    exact congrArg₂ max h1 h2
  have hinj : ∀ x y : Model, π x = π y → dist x y < 1 → x = y := by
    intro x y h hd
    obtain ⟨m, n, rfl⟩ := (hπeq x y).mp h
    rw [Prod.dist_eq] at hd
    have hd1 : dist x.1 (OMA.S_mo_397661.sign n * x.1 + m) < 1 :=
      lt_of_le_of_lt (le_max_left _ _) hd
    have hd2 : dist x.2 (x.2 + n) < 1 := lt_of_le_of_lt (le_max_right _ _) hd
    have hn : n = 0 := by
      by_contra hn
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, Complex.norm_intCast] at hd2
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      linarith
    subst hn
    have hm : m = 0 := by
      rw [show OMA.S_mo_397661.sign 0 = 1 from zpow_zero _, one_mul, dist_comm, dist_eq_norm,
        add_sub_cancel_left, Complex.norm_intCast] at hd1
      have h1 : |m| < 1 := by exact_mod_cast hd1
      exact Int.abs_lt_one_iff.mp h1
    subst hm
    simp [move, OMA.S_mo_397661.sign]
  have hInjOn : ∀ p : Model, Set.InjOn π (Metric.ball p (1 / 2 : ℝ)) := by
    intro p x hx y hy h
    apply hinj x y h
    have := dist_triangle x p y
    rw [Metric.mem_ball] at hx hy
    rw [dist_comm p y] at this
    linarith
  obtain ⟨chart, hcs, hct, hcsymm⟩ : ∃ chart : Model → OpenPartialHomeomorph KleinBundle Model,
      (∀ p, (chart p).source = π '' Metric.ball p (1 / 2 : ℝ)) ∧
      (∀ p, (chart p).target = Metric.ball p (1 / 2 : ℝ)) ∧ (∀ p, ⇑(chart p).symm = π) :=
    ⟨fun p => (OpenPartialHomeomorph.ofContinuousOpen
      (Set.InjOn.toPartialEquiv π (Metric.ball p (1 / 2 : ℝ)) (hInjOn p))
      hπc.continuousOn hopen Metric.isOpen_ball).symm, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have hC4 : ∀ q y, y ∈ Metric.ball q (1 / 2 : ℝ) → chart q (π y) = y := by
    intro q y hy
    have h := (chart q).right_inv (by rw [hct]; exact hy)
    rw [hcsymm] at h
    exact h
  have htrans : ∀ p q x, x ∈ overlap (chart p) (chart q) →
      ∃ m n : ℤ, (chart q ∘ (chart p).symm) =ᶠ[nhds x] move m n := by
    intro p q x hx
    obtain ⟨-, hx2⟩ := hx
    rw [hcs, Set.mem_preimage, hcsymm] at hx2
    obtain ⟨y, hy, hyx⟩ := hx2
    obtain ⟨m, n, rfl⟩ := (hπeq x y).mp hyx.symm
    refine ⟨m, n, Filter.eventually_of_mem
      ((Metric.isOpen_ball.preimage (hmc m n)).mem_nhds hy) fun x' hx' => ?_⟩
    show chart q ((chart p).symm x') = move m n x'
    rw [hcsymm]
    have h1 : π x' = π (move m n x') := (hπeq x' _).mpr ⟨m, n, rfl⟩
    rw [h1]
    exact hC4 q _ hx'
  have hmd : ∀ (m n : ℤ) (x : Model), HasFDerivAt (move m n)
      ((OMA.S_mo_397661.sign n • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
        (ContinuousLinearMap.snd ℝ ℂ ℂ)) x := by
    intro m n x
    exact ((hasFDerivAt_fst.const_mul (OMA.S_mo_397661.sign n)).add_const (m : ℂ)).prodMk
      (hasFDerivAt_snd.add_const (n : ℂ))
  have hL : ∀ (s : ℂ) (u : Model), ((s • ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      (ContinuousLinearMap.snd ℝ ℂ ℂ)) u = (s * u.1, u.2) := fun _ _ => rfl
  obtain ⟨ω, hω⟩ : ∃ ω : TwoForm, ∀ u v : Model,
      ω u v = u.1.re * v.1.im - u.1.im * v.1.re + (u.2.re * v.2.im - u.2.im * v.2.re) :=
    ⟨LinearMap.mk₂ ℝ (fun u v : Model =>
        u.1.re * v.1.im - u.1.im * v.1.re + (u.2.re * v.2.im - u.2.im * v.2.re))
      (fun a b c => by
        simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im]
        ring)
      (fun r a b => by
        simp only [Prod.smul_fst, Prod.smul_snd, Complex.smul_re, Complex.smul_im, smul_eq_mul]
        ring)
      (fun a b c => by
        simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im]
        ring)
      (fun r a b => by
        simp only [Prod.smul_fst, Prod.smul_snd, Complex.smul_re, Complex.smul_im, smul_eq_mul]
        ring),
      fun _ _ => rfl⟩
  have hIs : ∀ w : Model, Complex.I • w = (Complex.I * w.1, Complex.I * w.2) := fun _ => rfl
  have hωsmooth : ∀ k : WithTop ℕ∞,
      ContDiff ℝ k (fun x : Model × Model × Model => ω x.2.1 x.2.2) := by
    intro k
    have hre : ContDiff ℝ k (fun z : ℂ => z.re) := Complex.reCLM.contDiff
    have him : ContDiff ℝ k (fun z : ℂ => z.im) := Complex.imCLM.contDiff
    have e : (fun x : Model × Model × Model => ω x.2.1 x.2.2) = fun x =>
        x.2.1.1.re * x.2.2.1.im - x.2.1.1.im * x.2.2.1.re +
          (x.2.1.2.re * x.2.2.2.im - x.2.1.2.im * x.2.2.2.re) := funext fun x => hω _ _
    rw [e]
    have a1 : ContDiff ℝ k (fun x : Model × Model × Model => x.2.1) :=
      contDiff_fst.comp contDiff_snd
    have a2 : ContDiff ℝ k (fun x : Model × Model × Model => x.2.2) :=
      contDiff_snd.comp contDiff_snd
    have b1 : ContDiff ℝ k (fun x : Model × Model × Model => x.2.1.1) := contDiff_fst.comp a1
    have b2 : ContDiff ℝ k (fun x : Model × Model × Model => x.2.1.2) := contDiff_snd.comp a1
    have b3 : ContDiff ℝ k (fun x : Model × Model × Model => x.2.2.1) := contDiff_fst.comp a2
    have b4 : ContDiff ℝ k (fun x : Model × Model × Model => x.2.2.2) := contDiff_snd.comp a2
    exact (((hre.comp b1).mul (him.comp b3)).sub ((him.comp b1).mul (hre.comp b3))).add
      (((hre.comp b2).mul (him.comp b4)).sub ((him.comp b2).mul (hre.comp b4)))
  have hclosed : IsClosed {q : Model × Model | π q.1 = π q.2} := by
    refine isClosed_of_closure_subset ?_
    rintro ⟨x0, y0⟩ hz
    have hcl := Metric.mem_closure_iff.mp hz
    obtain ⟨⟨x1, y1⟩, h1, d1⟩ := hcl (1 / 4) (by norm_num)
    obtain ⟨m, n, rfl⟩ := (hπeq x1 y1).mp h1
    rw [Prod.dist_eq] at d1
    have d1a : dist x0 x1 < 1 / 4 := lt_of_le_of_lt (le_max_left _ _) d1
    have d1b : dist y0 (move m n x1) < 1 / 4 := lt_of_le_of_lt (le_max_right _ _) d1
    suffices hy0 : y0 = move m n x0 by exact (hπeq x0 y0).mpr ⟨m, n, hy0⟩
    apply eq_of_forall_dist_le
    intro ε hε
    obtain ⟨⟨x2, y2⟩, h2, d2⟩ := hcl (min (ε / 2) (1 / 4)) (by positivity)
    obtain ⟨m', n', rfl⟩ := (hπeq x2 y2).mp h2
    rw [Prod.dist_eq] at d2
    have d2a : dist x0 x2 < min (ε / 2) (1 / 4) := lt_of_le_of_lt (le_max_left _ _) d2
    have d2b : dist y0 (move m' n' x2) < min (ε / 2) (1 / 4) :=
      lt_of_le_of_lt (le_max_right _ _) d2
    have hmin1 := min_le_left (ε / 2) (1 / 4)
    have hmin2 := min_le_right (ε / 2) (1 / 4)
    have e1 := hiso m n x0 x1
    have e2 := hiso m' n' x2 x0
    have c1 := dist_comm (move m n x1) y0
    have c2 := dist_comm x2 x0
    have hA : move m n x0 = move m' n' x0 := by
      apply hinj
      · exact ((hπeq x0 _).mpr ⟨m, n, rfl⟩).symm.trans ((hπeq x0 _).mpr ⟨m', n', rfl⟩)
      · have t1 := dist_triangle (move m n x0) y0 (move m' n' x0)
        have t2 := dist_triangle (move m n x0) (move m n x1) y0
        have t3 := dist_triangle y0 (move m' n' x2) (move m' n' x0)
        linarith
    rw [hA]
    have t3 := dist_triangle y0 (move m' n' x2) (move m' n' x0)
    linarith
  refine Or.inr ⟨(t2Space_iff_of_isOpenQuotientMap ⟨hπs, hπc, hopen⟩).mpr hclosed,
    TopologicalSpace.Quotient.secondCountableTopology (by rw [hπ] at hopen; exact hopen),
    hπs.connectedSpace hπc, ⟨{
      charts := fun i => chart (Function.surjInv hπs i)
      mem_chart := fun i => by
        show i ∈ (chart (Function.surjInv hπs i)).source
        rw [hcs]
        exact ⟨_, Metric.mem_ball_self (by norm_num), Function.surjInv_eq hπs i⟩
      holomorphic := fun _ _ x hx => by
        obtain ⟨m, n, hev⟩ := htrans _ _ x hx
        exact ((hmcd m n _).contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt
      form := fun _ _ => ω
      smooth := fun _ => (hωsmooth _).contDiffOn
      alternating := fun _ _ _ u => by
        show ω u u = 0
        rw [hω]
        ring
      hermitian := fun _ _ _ u v => by
        show ω (Complex.I • u) (Complex.I • v) = ω u v
        rw [hω, hω, hIs, hIs]
        simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
        ring
      positive := fun _ _ _ u hu => by
        show 0 < ω u (Complex.I • u)
        have key : ω u (Complex.I • u) = Complex.normSq u.1 + Complex.normSq u.2 := by
          rw [hω, hIs]
          simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
            Complex.normSq_apply]
          ring
        rw [key]
        by_cases h : u.1 = 0
        · have h' : u.2 ≠ 0 := fun h' => hu (Prod.ext h h')
          have := Complex.normSq_pos.mpr h'
          have := Complex.normSq_nonneg u.1
          linarith
        · have := Complex.normSq_pos.mpr h
          have := Complex.normSq_nonneg u.2
          linarith
      closed := fun _ x _ u v w => by
        show fderiv ℝ (fun _ : Model => ω v w) x u + fderiv ℝ (fun _ : Model => ω w u) x v +
          fderiv ℝ (fun _ : Model => ω u v) x w = 0
        simp
      compatible := fun i j x hx u v => by
        obtain ⟨m, n, hev⟩ := htrans _ _ x hx
        show ω (fderiv ℝ (chart (Function.surjInv hπs j) ∘ (chart (Function.surjInv hπs i)).symm)
            x u) (fderiv ℝ (chart (Function.surjInv hπs j) ∘
            (chart (Function.surjInv hπs i)).symm) x v) = ω u v
        rw [hev.fderiv_eq, (hmd m n x).fderiv, hL, hL, hω, hω]
        rcases hs n with h | h
        · rw [h]
          simp only [one_mul]
        · rw [h]
          simp only [neg_one_mul, Complex.neg_re, Complex.neg_im]
          ring }⟩⟩
