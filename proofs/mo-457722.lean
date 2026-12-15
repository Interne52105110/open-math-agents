import OMAStatements.S_mo_457722
import Mathlib

/-!
Differentiate Haar invariance under the three coordinate rotations.
Combining two derivatives eliminates the conjugate variables and gives
a recurrence for the monomial integrals. Expand the formal polynomial last.
-/

open scoped Quaternion in
open MeasureTheory OMA.S_mo_457722 in
theorem OMA.solution : type_of% @OMA.S_mo_457722.main := by
  classical
  have hp : IsProbabilityMeasure haar := ⟨Measure.haarMeasure_self⟩
  have hl : haar.IsMulLeftInvariant := by unfold haar; infer_instance
  have cr : Continuous fun q : K => (q : ℍ).re :=
    Quaternion.continuous_re.comp continuous_subtype_val
  have ci : Continuous fun q : K => (q : ℍ).imI :=
    Quaternion.continuous_imI.comp continuous_subtype_val
  have cj : Continuous fun q : K => (q : ℍ).imJ :=
    Quaternion.continuous_imJ.comp continuous_subtype_val
  have ck : Continuous fun q : K => (q : ℍ).imK :=
    Quaternion.continuous_imK.comp continuous_subtype_val
  let A : C(K, ℂ) := ⟨α, by unfold α; simp only [Complex.mk_eq_add_mul_I]; fun_prop⟩
  let B : C(K, ℂ) := ⟨β, by unfold β; simp only [Complex.mk_eq_add_mul_I]; fun_prop⟩
  let C := star A
  let D := star B
  have integ (f : C(K, ℂ)) : Integrable f haar :=
    integrableOn_univ.mp (f.continuous.continuousOn.integrableOn_compact isCompact_univ)
  let L : C(K, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ q, f q ∂haar
      map_add' := fun f g => integral_add (integ f) (integ g)
      map_smul' := fun z f => integral_smul z f }
  let J := L.mkContinuous 1 (by
    intro f
    simpa [L] using (norm_integral_le_of_norm_le_const (μ := haar) (f := f)
      (Filter.Eventually.of_forall fun q => f.norm_coe_le_norm q)))
  let M (a b c d : ℕ) := J (A^a * C^b * B^c * D^d)
  let R (X Y : C(K, ℂ)) (t : ℝ) := Real.cos t • X + Real.sin t • Y
  have dr (X Y : C(K, ℂ)) : HasDerivAt (R X Y) Y 0 := by
    simpa [R] using! (((Real.hasDerivAt_cos 0).smul_const X).add
      ((Real.hasDerivAt_sin 0).smul_const Y))
  let T (a b c d : ℕ) (X Y Z W : C(K, ℂ)) :=
    (((a : C(K, ℂ)) * A^(a-1) * X * C^b + A^a * (b * C^(b-1) * Y)) * B^c +
      A^a * C^b * (c * B^(c-1) * Z)) * D^d + A^a * C^b * B^c * (d * D^(d-1) * W)
  have inv (X Z : C(K, ℂ)) (h : ∀ t, ∃ u : K, ∀ q : K,
      R A X t q = α (u*q) ∧ R B Z t q = β (u*q)) (a b c d : ℕ) :
      J (T a b c d X (star X) Z (star Z)) = 0 := by
    let F := R A X ^ a * R C (star X) ^ b * R B Z ^ c * R D (star Z) ^ d
    have df : HasDerivAt F (T a b c d X (star X) Z (star Z)) 0 := by
      simpa [T, R, F] using ((((dr A X).pow a).mul ((dr C (star X)).pow b)).mul
        ((dr B Z).pow c)).mul ((dr D (star Z)).pow d)
    have eq : (J ∘ F) = fun _ => M a b c d := by
      funext t
      obtain ⟨u, hu⟩ := h t
      change (∫ q, F t q ∂haar) = ∫ q, (A^a * C^b * B^c * D^d) q ∂haar
      refine Eq.trans ?_ (integral_mul_left_eq_self (fun q => (A^a * C^b * B^c * D^d) q) u)
      apply integral_congr_ae
      filter_upwards with q
      obtain ⟨e, f⟩ := hu q
      simp [F, C, D, R, A, B, -Complex.ofReal_cos, -Complex.ofReal_sin] at e f ⊢
      rw [← e, ← f]
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    have dd := (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 df
    change HasDerivAt (J ∘ F) (J _) 0 at dd
    rw [eq] at dd
    exact dd.unique (hasDerivAt_const _ _)
  have unit (q : ℍ) (h : Quaternion.normSq q = 1) : q ∈ unitary ℍ := by
    simp [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, h]
  let mk (a b c d : ℝ) (h : a^2+b^2+c^2+d^2=1) : K :=
    ⟨⟨a,b,c,d⟩, unit _ ((Quaternion.normSq_def' (⟨a,b,c,d⟩ : ℍ)).trans h)⟩
  have ma (u q : K) : α (u*q) = α u * α q - β u * star (β q) := by
    change Complex.mk (((u:ℍ)*(q:ℍ)).re) (((u:ℍ)*(q:ℍ)).imI) = _
    rw [Quaternion.re_mul, Quaternion.imI_mul]
    apply Complex.ext <;> simp [α,β] <;> ring
  have mb (u q : K) : β (u*q) = α u * β q + β u * star (α q) := by
    change Complex.mk (((u:ℍ)*(q:ℍ)).imJ) (((u:ℍ)*(q:ℍ)).imK) = _
    rw [Quaternion.imJ_mul, Quaternion.imK_mul]
    apply Complex.ext <;> simp [α,β] <;> ring
  have vj := inv (-D) C (by
    intro t
    refine ⟨mk (Real.cos t) 0 (Real.sin t) 0 (by simp), ?_⟩
    intro q
    rw [ma, mb]
    constructor <;> apply Complex.ext <;>
      simp [R, A, B, C, D, α, β, mk, -Complex.ofReal_cos, -Complex.ofReal_sin]
    ring)
  let U : C(K, ℂ) := ContinuousMap.const K Complex.I
  have us : star U = -U := by apply ContinuousMap.ext; intro q; simp [U]
  have uu : U^2 = -1 := by apply ContinuousMap.ext; intro q; simp [U, Complex.I_sq]
  have ju (f : C(K, ℂ)) : J (U * f) = Complex.I * J f := J.map_smul Complex.I f
  have vk := inv (-(U*D)) (U*C) (by
    intro t
    refine ⟨mk (Real.cos t) 0 0 (Real.sin t) (by simp), ?_⟩
    intro q
    rw [ma, mb]
    constructor <;> apply Complex.ext <;>
      simp [R, A, B, C, D, U, α, β, mk, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring)
  have vi := inv (U*A) (U*B) (by
    intro t
    refine ⟨mk (Real.cos t) (Real.sin t) 0 0 (by simp), ?_⟩
    intro q
    rw [ma, mb]
    constructor <;> apply Complex.ext <;>
      simp [R, A, B, U, α, β, mk, -Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring)
  clear ma mb inv mk unit dr R
  have scale (n : ℕ) (f : C(K, ℂ)) : J (n * f) = n * J f := by
    simpa only [nsmul_eq_mul] using map_nsmul J n f
  have cancel (n : ℕ) (x : C(K, ℂ)) : (n : C(K, ℂ)) * x^(n-1) * x = n * x^n := by
    cases n with
    | zero => simp
    | succ n => rw [Nat.succ_sub_one, mul_assoc, ← pow_succ]
  have pureM (a b : ℕ) (hab : a ≠ b) : M a b 0 0 = 0 := by
    have e := vi a b 0 0
    rw [star_mul, star_mul, us] at e
    have ee : T a b 0 0 (U*A) (star A * -U) (U*B) (star B * -U) =
        U * (a * (A^a*C^b) - b * (A^a*C^b)) := by
      change T a b 0 0 (U*A) (C * -U) (U*B) (D * -U) = _
      simp only [T, pow_zero, Nat.cast_zero, zero_mul, mul_zero, add_zero, mul_one]
      linear_combination U * C^b * cancel a A - U * A^a * cancel b C
    rw [ee, ju, map_sub, scale, scale, ← sub_mul] at e
    have ne : (a : ℂ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab)
    simpa [M] using (mul_eq_zero.mp (mul_eq_zero.mp e |>.resolve_left Complex.I_ne_zero)).resolve_left ne
  have recM (a b c d : ℕ) :
      ((a:ℂ)+1) * M a b c (d+1) = c * M (a+1) (b+1) (c-1) d := by
    have x := vj (a+1) b c d
    have y := vk (a+1) b c d
    simp only [star_neg, star_mul, us, show star D = B from star_star B,
      show star C = A from star_star A] at x y
    let P := A^a*C^b*B^c*D^(d+1)
    let Q := A^(a+1)*C^(b+1)*B^(c-1)*D^d
    have eq : T (a+1) b c d (-D) (-B) C A -
        U * T (a+1) b c d (-(U*D)) (-(B * -U)) (U*C) (A * -U) =
        (c * Q - ((a+1:ℕ) : C(K, ℂ)) * P) + (c * Q - ((a+1:ℕ) : C(K, ℂ)) * P) := by
      simp only [T, P, Q, Nat.succ_sub_one, pow_succ]
      ring_nf
      simp only [uu]
      ring
    have z := congrArg J eq
    rw [map_sub, ju, x, y, map_add, map_sub, scale, scale, Nat.cast_add, Nat.cast_one] at z
    change ((a:ℂ)+1) * J P = c * J Q
    linear_combination z / 2
  have conjM (a b c d : ℕ) : star (M a b c d) = M b a d c := by
    change (starRingEnd ℂ) (∫ q, (A^a*C^b*B^c*D^d) q ∂haar) = ∫ q, (A^b*C^a*B^d*D^c) q ∂haar
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with q
    simp [C, D]
    ring
  have nz (n : ℕ) : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have off (a b c d : ℕ) (h : c ≤ d) (hne : ¬ (a = b ∧ c = d)) : M a b c d = 0 := by
    induction d generalizing a b c with
    | zero =>
      obtain rfl : c = 0 := by omega
      exact pureM a b (by omega)
    | succ d ih =>
      apply (mul_eq_zero.mp (show ((a:ℂ)+1)*M a b c (d+1) = 0 from ?_)).resolve_left (nz a)
      rw [recM]
      cases c with
      | zero => simp
      | succ c => rw [ih _ _ _ (by omega) (by omega), mul_zero]
  have un : A*C+B*D = 1 := by
    apply ContinuousMap.ext
    intro q
    have e := (Unitary.mem_iff.mp q.property).1
    rw [Quaternion.star_mul_self] at e
    have s : Quaternion.normSq (q : ℍ) = 1 := congrArg (fun x : ℍ => x.re) e
    rw [Quaternion.normSq_def'] at s
    apply Complex.ext
    · simp [A,B,C,D,α,β]
      linear_combination s
    · simp [A,B,C,D,α,β]
      ring
  have base (a : ℕ) : M a a 0 0 = 1 / ((a:ℂ)+1) := by
    induction a with
    | zero =>
      change (∫ q, (A^0*C^0*B^0*D^0) q ∂haar) = _
      simp
    | succ a ih =>
      have add : M (a+1) (a+1) 0 0 + M a a 1 1 = M a a 0 0 := by
        unfold M
        rw [← map_add]
        congr 1
        simp only [pow_zero, pow_succ, mul_one]
        linear_combination A^a*C^a * un
      rw [ih] at add
      have e := recM a a 1 0
      rw [Nat.cast_one, one_mul] at e
      rw [Nat.cast_succ, eq_div_iff (by exact_mod_cast Nat.succ_ne_zero (a+1))]
      linear_combination ((a:ℂ)+1) * add - e + div_mul_cancel₀ (1:ℂ) (nz a)
  have diag (a c : ℕ) : M a a c c =
      (a.factorial : ℂ) * c.factorial / (a+c+1).factorial := by
    induction c generalizing a with
    | zero =>
      rw [base, Nat.add_zero, Nat.factorial_succ, Nat.factorial_zero]
      push_cast
      have nf : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
      field_simp [nz a, nf]
    | succ c ih =>
      have e := recM a a (c+1) c
      rw [Nat.succ_sub_one, ih, show a+1+c = a+(c+1) by omega,
        Nat.factorial_succ a] at e
      rw [Nat.factorial_succ c]
      push_cast at e ⊢
      apply mul_left_cancel₀ (nz a)
      rw [e]
      ring
  have moment (e : Fin 4 →₀ ℕ) : M (e 0) (e 1) (e 2) (e 3) = weight e := by
    unfold weight
    split
    next h => rw [← h.1, ← h.2, diag]
    next h =>
      rcases le_total (e 2) (e 3) with l | l
      · exact off _ _ _ _ l h
      · rw [← conjM, off _ _ _ _ l (by omega), star_zero]
  let V (q : K) : Fin 4 → ℂ := ![α q, star (α q), β q, star (β q)]
  have ev {n : ℕ} (i j : Fin (n+1)) (q : K) :
      MvPolynomial.eval (V q) (formalPhi i j) = phi i j q := by
    unfold formalPhi phi
    rw [← Polynomial.coeff_map]
    simp [V]
  intro n₀ n₁ n₂ i j k l r s
  let p := formalPhi i j * formalPhi k l * formalPhi r s
  have ex (q : K) : phi i j q * phi k l q * phi r s q =
      ∑ e ∈ p.support, p.coeff e * (A^(e 0)*C^(e 1)*B^(e 2)*D^(e 3)) q := by
    rw [← ev i j, ← ev k l, ← ev r s, ← map_mul, ← map_mul, MvPolynomial.eval_eq']
    simp [Fin.prod_univ_succ, V, A, B, C, D, p, mul_assoc]
  simp_rw [ex]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro e _
    rw [integral_const_mul, ← moment]
    rfl
  · intro e _
    exact (integ (A^(e 0)*C^(e 1)*B^(e 2)*D^(e 3))).const_mul _
