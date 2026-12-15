import OMAStatements.S_mo_421716
import Mathlib

/-!
Solve the triangular equations by scalar inversion and construct the recursion
by well-founded induction. For the limits use y' = z and z' = c y. The derivative
of x z - y is c x y, and subtracting the quadratic correction gives a derivative
proportional to x times the previous remainder.
-/

open OMA.S_mo_421716 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_421716.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m R S T U a b c d e
    have solve (n : ℝ) (hn : n ≠ 0) (x y : Matrix (Fin m) (Fin m) ℝ) :
        n • x + y = 0 ↔ x = n⁻¹ • (-y) := by
      rw [add_eq_zero_iff_eq_neg, eq_inv_smul_iff₀ hn]
    simp only [smul_eq_zero, OfNat.ofNat_ne_zero, false_or, add_assoc,
      solve 3 (by norm_num), solve 4 (by norm_num), solve 5 (by norm_num), solve 6 (by norm_num)]
    apply and_congr_right
    intro ha
    subst a
    simp only [zero_mul, mul_zero, zero_add]
    have hb : (3 : ℝ)⁻¹ • (-R) = -(1/3 : ℝ) • R := by module
    have hc : (4 : ℝ)⁻¹ • (-S) = -(1/4 : ℝ) • S := by module
    rw [hb, hc]
    apply and_congr_right
    intro h
    subst b
    apply and_congr_right
    intro h
    subst c
    simp only [smul_mul_assoc, mul_smul_comm]
    apply and_congr <;> apply iff_of_eq <;> congr 1 <;> module
  · intro m R S T F G H r hr
    constructor
    · intro i j
      simp only [F, G, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      have h := hasDerivAt_id' r
      convert! ((((h.inv hr).mul_const ((1 : Matrix (Fin m) (Fin m) ℝ) i j)).sub
        ((h.mul_const (R i j)).const_mul (1/3))).sub
        (((h.pow 2).mul_const (S i j)).const_mul (1/4))).sub
        ((h.pow 3).mul_const (((1/10 : ℝ) • T + (1/45 : ℝ) • (R*R)) i j)) using 1
      ring
    · let V := (1/10 : ℝ) • T + (1/45 : ℝ) • (R*R)
      have h : V = (1/10 : ℝ) • T + (1/45 : ℝ) • (R*R) := rfl
      dsimp only [F, G, H]
      rw [← h]
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have hv : V i j = 1/10 * T i j + 1/45 * (R*R) i j := rfl
      rw [hv]
      field_simp
      ring
  · intro m c
    let M := Matrix (Fin m) (Fin m) ℝ
    let F (n : ℕ) (f : ∀ i, i < n → M) : M :=
      match n with
      | 0 => 0
      | k+1 => -((↑(k+3 : ℕ) : ℝ)⁻¹) •
          ((∑ j ∈ Finset.range (k+1), (if h : j < k+1 then f j h else 0) *
            f (k-j) (by omega)) + c k)
    let A : ℕ → M := Nat.lt_wfRel.wf.fix (C := fun _ => M) F
    have ha (k : ℕ) : A (k+1) = -((↑(k+3 : ℕ) : ℝ)⁻¹) •
        ((∑ j ∈ Finset.range (k+1), A j * A (k-j)) + c k) := by
      conv_lhs => unfold A; rw [WellFounded.fix_eq]
      dsimp only [F]
      apply congrArg (fun x : M => -((↑(k+3 : ℕ) : ℝ)⁻¹) • (x + c k))
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [dif_pos (Finset.mem_range.mp hj)]
    have az : A 0 = 0 := by unfold A; rw [WellFounded.fix_eq]
    refine ⟨A, ⟨az, fun k => ?_⟩, ?_⟩
    · have hn : (↑(k+3 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [ha, neg_smul, smul_neg, smul_inv_smul₀ hn]
      abel
    · rintro B ⟨bz,hb⟩
      funext n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        cases n with
        | zero => exact bz.trans az.symm
        | succ k =>
          have hn : (↑(k+3 : ℕ) : ℝ) ≠ 0 := by positivity
          have e := hb k
          rw [add_assoc, add_eq_zero_iff_eq_neg] at e
          rw [ha, neg_smul, ← smul_neg, eq_inv_smul_iff₀ hn, e]
          apply congrArg (fun x : M => -(x + c k))
          exact Finset.sum_congr rfl fun j hj => by
            rw [ih j (Finset.mem_range.mp hj), ih (k-j) (by omega)]
  · intro l hl sp sn
    have expansion (y z : ℝ → ℝ) (c : ℝ) (hy : ∀ r, HasDerivAt y (z r) r)
        (hz : ∀ r, HasDerivAt z (c*y r) r) (y0 : y 0 = 0) (z0 : z 0 ≠ 0) :
        Tendsto (fun r => (z r / y r - (r⁻¹ + c/3*r)) / r^3)
          (𝓝[≠] (0 : ℝ)) (𝓝 (-(c^2/45))) := by
      have vanish (f : ℝ → ℝ) (d : ℝ → ℝ) (hf : ∀ x, HasDerivAt f (d x) x)
          (h0 : f 0 = 0) : Tendsto f (𝓝[≠] 0) (𝓝 0) :=
        by
          have h : Tendsto f (𝓝[≠] 0) (𝓝 (f 0)) := (hf 0).continuousAt.continuousWithinAt
          rwa [h0] at h
      have idd (x : ℝ) := hasDerivAt_id' x
      have yl : Tendsto (fun x => y x / x) (𝓝[≠] 0) (𝓝 (z 0)) := by
        refine HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall hy)
          (g' := fun _ => 1) (Eventually.of_forall idd)
          (Eventually.of_forall fun _ => one_ne_zero) (vanish y z hy y0)
          nhdsWithin_le_nhds ?_
        simp only [div_one]
        exact (hz 0).continuousAt.continuousWithinAt
      let A (x : ℝ) := x*z x-y x
      have da (x : ℝ) : HasDerivAt A (c*x*y x) x := by
        unfold A
        convert! ((idd x).mul (hz x)).sub (hy x) using 1
        ring
      have powD (n : ℕ) (x : ℝ) :
          HasDerivAt (fun r : ℝ => r^(n+1)) (((n:ℝ)+1)*x^n) x := by
        simpa using! (idd x).pow (n+1)
      have al : Tendsto (fun x => A x / x^3) (𝓝[≠] 0) (𝓝 (c/3*z 0)) := by
        refine HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall da)
          (Eventually.of_forall (powD 2)) ?_ (vanish A _ da (by simp [A, y0]))
          (vanish _ _ (powD 2) (by norm_num)) ?_
        · filter_upwards [self_mem_nhdsWithin] with x hx
          change x ≠ 0 at hx
          positivity
        · apply (yl.const_mul (c/3)).congr'
          filter_upwards [self_mem_nhdsWithin] with x hx
          change x ≠ 0 at hx
          norm_num
          field_simp
      let B (x : ℝ) := A x - c/3*x^2*y x
      have db (x : ℝ) : HasDerivAt B (-c/3*x*A x) x := by
        unfold B
        convert! (da x).sub (((powD 1 x).const_mul (c/3)).mul (hy x)) using 1
        unfold A
        ring
      have bl : Tendsto (fun x => B x / x^5) (𝓝[≠] 0) (𝓝 (-c/15*(c/3*z 0))) := by
        refine HasDerivAt.lhopital_zero_nhdsNE (Eventually.of_forall db)
          (Eventually.of_forall (powD 4)) ?_ (vanish B _ db (by simp [B,A,y0]))
          (vanish _ _ (powD 4) (by norm_num)) ?_
        · filter_upwards [self_mem_nhdsWithin] with x hx
          change x ≠ 0 at hx
          positivity
        · apply (al.const_mul (-c/15)).congr'
          filter_upwards [self_mem_nhdsWithin] with x hx
          change x ≠ 0 at hx
          norm_num
          field_simp
          ring
      have eq : -c/15*(c/3*z 0) / z 0 = -(c^2/45) := by
        field_simp
        ring
      rw [← eq]
      apply (bl.div yl z0).congr'
      filter_upwards [self_mem_nhdsWithin, yl.eventually_ne z0] with x hx h
      change x ≠ 0 at hx
      have hxy : y x ≠ 0 := (div_ne_zero_iff.mp h).1
      rw [Pi.div_apply]
      unfold B A
      field_simp
      ring
    let y (x : ℝ) := Real.sin (l*x)
    let z (x : ℝ) := l * Real.cos (l*x)
    let u (x : ℝ) := Real.exp (l*x) - Real.exp (-(l*x))
    let v (x : ℝ) := l * (Real.exp (l*x) + Real.exp (-(l*x)))
    have d (r : ℝ) := (hasDerivAt_id' r).const_mul l
    have dy (r : ℝ) : HasDerivAt y (z r) r := by
      simpa [y,z,mul_comm] using! (d r).sin
    have dz (r : ℝ) : HasDerivAt z (-(l^2)*y r) r := by
      unfold z y
      convert! ((d r).cos.const_mul l) using 1
      ring
    have dn (r : ℝ) : HasDerivAt (fun x => -(l*x)) (-(l*1)) r := (d r).neg
    have du (r : ℝ) : HasDerivAt u (v r) r := by
      unfold u v
      convert! (d r).exp.sub (dn r).exp using 1
      ring
    have dv (r : ℝ) : HasDerivAt v (l^2*u r) r := by
      unfold u v
      convert! (((d r).exp.add (dn r).exp).const_mul l) using 1
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro r hr
      change y r ≠ 0 at hr
      change HasDerivAt (fun x => z x / y x) (-((z r / y r)^2)-l^2) r
      convert! (dz r).div (dy r) hr using 1
      field_simp
      ring
    · simpa only [neg_div, neg_mul, ← sub_eq_add_neg, neg_sq, show (l^2)^2 = l^4 by ring] using!
        expansion y z (-(l^2)) dy dz (by simp [y]) (by simp [z, hl.ne'])
    · intro r hr
      have hn : u r ≠ 0 := by
        unfold u
        rw [sub_ne_zero, Ne, Real.exp_eq_exp]
        intro e
        exact mul_ne_zero hl.ne' hr (by linarith)
      change HasDerivAt (fun x => v x / u x) (-((v r / u r)^2)+l^2) r
      convert! (dv r).div (du r) hn using 1
      field_simp
      ring
    · simpa only [show (l^2)^2 = l^4 by ring] using!
        expansion u v (l^2) du dv (by simp [u]) (by simp [v, hl.ne'])
