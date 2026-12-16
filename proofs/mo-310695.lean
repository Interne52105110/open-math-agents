import OMAStatements.S_mo_310695
import Mathlib

/-!
The integer shears on the torus have spectral gap. Two copies of the nonzero
frequency lattice inject back into it by shearing along the larger coordinate.
On the other hand each countable orbit has a small open neighborhood. Shrinking
these neighborhoods along generators gives almost invariant bumps, and finite
subcovers let the bumps visit every point infinitely often.
-/

open MeasureTheory Filter UnitAddTorus AddCircle Set OMA.S_mo_310695 in
open scoped Topology ENNReal ComplexConjugate in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310695.main) := by
  classical
  intro claim
  let _ : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  have : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  let X := UnitAddTorus (Fin 2)
  let Z := Fin 2 → ℤ
  let μ : Measure X := volume
  have : IsProbabilityMeasure μ := by unfold μ X; infer_instance
  let J := Bool × Bool
  let G := FreeGroup J
  have : Countable G := Function.Surjective.countable
    (show Function.Surjective (@FreeGroup.mk J) from fun g => Quot.exists_rep g)
  let k (b : Bool) : ℤ := if b then 3 else -3
  let T (a : ℤ) (b : Bool) (x : X) : X :=
    if b then ![x 0 + a • x 1, x 1] else ![x 0, x 1 + a • x 0]
  have tc (a b) : Continuous (T a b) := by
    cases b <;> apply continuous_pi <;> intro i <;> fin_cases i <;> simp [T] <;> fun_prop
  have ti (a b) (x : X) : T (-a) b (T a b x) = x := by
    funext i
    cases b <;> fin_cases i <;> simp [T]
  let gen (j : J) : X ≃ₜ X :=
    { toFun := T (k j.1) j.2
      invFun := T (-(k j.1)) j.2
      left_inv := ti _ _
      right_inv := by intro x; simpa using ti (-(k j.1)) j.2 x
      continuous_toFun := tc _ _
      continuous_invFun := tc _ _ }
  let R : G →* (X ≃ₜ X) := FreeGroup.lift gen
  let _ : MulAction G X :=
    { smul := fun g x => R g x
      one_smul := by intro x; change R 1 x = x; rw [map_one]; rfl
      mul_smul := by intro g h x; change R (g*h) x = R g (R h x); rw [map_mul]; rfl }
  have act (g : G) (x : X) : g • x = R g x := rfl
  have ga (j : J) (x : X) : FreeGroup.of j • x = T (k j.1) j.2 x := by
    rw [act]
    change FreeGroup.lift gen (FreeGroup.of j) x = _
    rw [FreeGroup.lift_apply_of]
    rfl
  have mp (g : G) : MeasurePreserving (fun x : X => g • x) μ μ := by
    have add (h : G) : ∀ x y : X, h • (x + y) = h • x + h • y := by
      induction h using FreeGroup.induction_on with
      | C1 => simp
      | of j =>
        intro x y
        simp only [ga]
        obtain ⟨a,b⟩ := j
        funext i
        cases b <;> fin_cases i
        · rfl
        · change (x 1 + y 1) + k a • (x 0 + y 0) = (x 1 + k a • x 0) + (y 1 + k a • y 0)
          rw [smul_add, add_add_add_comm]
        · change (x 0 + y 0) + k a • (x 1 + y 1) = (x 0 + k a • x 1) + (y 0 + k a • y 1)
          rw [smul_add, add_add_add_comm]
        · rfl
      | inv_of j ih =>
        intro x y
        apply (MulAction.injective (FreeGroup.of j))
        dsimp only
        rw [ih, smul_inv_smul, smul_inv_smul, smul_inv_smul]
      | mul g h hg hh => intro x y; rw [mul_smul, hh, hg, mul_smul, mul_smul]
    let f : X →+ X :=
      { toFun := fun x => g • x
        map_zero' := by simpa using (add g 0 0).symm
        map_add' := add g }
    exact AddMonoidHom.measurePreserving (f := f) (R g).continuous (R g).surjective
      rfl
  let D (j : J) (m : Z) : Z :=
    if j.2 then ![m 0, m 1 + k j.1 * m 0] else ![m 0 + k j.1 * m 1, m 1]
  have char (j : J) (m : Z) (x : X) :
      mFourier (-m) (FreeGroup.of j • x) = mFourier (-(D j m)) x := by
    rw [ga]
    obtain ⟨a,b⟩ := j
    clear * - a b m x
    have splitChar (p q t : ℤ) (u v : UnitAddCircle) :
        fourier p (u + t • v) * fourier q v =
        fourier p u * fourier (q + t * p) v := by
      rw [fourier_add, fourier_apply, smul_add, toCircle_add, Circle.coe_mul,
        ← mul_smul, mul_comm p t]
      simp only [fourier_apply]
      ring
    simp only [mFourier, ContinuousMap.coe_mk, Fin.prod_univ_two]
    cases b
    · change fourier (-m 0) (x 0) * fourier (-m 1) (x 1 + k a • x 0) =
        fourier (-(m 0 + k a * m 1)) (x 0) * fourier (-m 1) (x 1)
      rw [mul_comm, splitChar, mul_comm, mul_neg, ← neg_add]
    · change fourier (-m 0) (x 0 + k a • x 1) * fourier (-m 1) (x 1) =
        fourier (-m 0) (x 0) * fourier (-(m 1 + k a * m 0)) (x 1)
      rw [splitChar, mul_neg, ← neg_add]
  let P (f : X → ℂ) (m : Z) := mFourierCoeff f m
  have parse (f : X → ℂ) (hf : MemLp f 2 μ) :
      HasSum (fun m => ‖P f m‖ ^ 2) (∫ x, ‖f x‖ ^ 2 ∂μ) := by
    clear * - P hf
    have eq (m : Z) : P f m = mFourierCoeff (hf.toLp f) m := by
      apply integral_congr_ae
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx]
    simp_rw [eq]
    rw [show (∫ x, ‖f x‖ ^ 2 ∂μ) = ∫ x, ‖hf.toLp f x‖ ^ 2 ∂μ from
      integral_congr_ae (hf.coeFn_toLp.symm.fun_comp (fun z => ‖z‖ ^ 2))]
    exact hasSum_sq_mFourierCoeff _
  let L (b : Bool) (m : Z) : J := (b, decide (|m 1| ≤ |m 0|))
  let E (p : Bool × Z) := D (L p.1 p.2) p.2
  have nz (m : Z) (hm : m ≠ 0) : m 0 ≠ 0 ∨ m 1 ≠ 0 := by
    by_contra! h
    apply hm
    funext i
    fin_cases i
    · exact h.1
    · exact h.2
  have inj (p q : Bool × Z) (hp : p.2 ≠ 0) (he : E p = E q) : p = q := by
    clear * - nz hp he
    obtain ⟨b,m⟩ := p
    obtain ⟨c,n⟩ := q
    have h := nz m hp
    have e := congrFun he 0
    have f := congrFun he 1
    have ext : m 0 = n 0 → m 1 = n 1 → m = n := by
      intro u v
      funext i
      fin_cases i <;> assumption
    by_cases hm : |m 1| ≤ |m 0| <;> by_cases hn : |n 1| ≤ |n 0| <;>
      cases b <;> cases c <;> simp [E,D,L,k,hm,hn] at e f ⊢ <;>
      simp only [abs_eq_max_neg] at hm hn <;> (try apply ext) <;> omega
  have gap (A : Set X) (hA : MeasurableSet A) :
      μ.real A * (1 - μ.real A) ≤
        12 * ∑ j : J, μ.real (symmDiff A ((fun x => FreeGroup.of j • x) '' A)) := by
    clear * - mp ga R char parse inj hA
    let B (j : J) := (fun x => FreeGroup.of j • x) '' A
    have hB (j) : MeasurableSet (B j) :=
      (R (FreeGroup.of j)).toMeasurableEquiv.measurableEmbedding.measurableSet_image' hA
    let I (s : Set X) := s.indicator (fun _ => (1 : ℂ))
    have mem (s : Set X) (hs : MeasurableSet s) : MemLp (I s) 2 μ :=
      (memLp_const (1 : ℂ)).indicator hs
    let w (m : Z) := ‖P (I A) m‖ ^ 2
    have hw : HasSum w (μ.real A) := by
      clear * - mem hA parse
      convert parse _ (mem A hA) using 1
      rw [← integral_indicator_one hA]
      apply integral_congr_ae
      filter_upwards with x
      by_cases h : x ∈ A <;> simp [I,h]
    have w0 : w 0 = μ.real A ^ 2 := by
      clear * - hA
      change ‖∫ x, mFourier (-(0 : Fin 2 → ℤ)) x • I A x ∂μ‖ ^ 2 = _
      rw [neg_zero, mFourier_zero]
      simp only [ContinuousMap.one_apply, one_smul, I, integral_indicator_const _ hA,
        norm_smul, norm_one, mul_one, Real.norm_of_nonneg measureReal_nonneg]
    let err (j : J) (m : Z) := ‖P (I A - I (B j)) m‖ ^ 2
    have herr (j : J) : HasSum (err j) (μ.real (symmDiff A (B j))) := by
      convert parse _ ((mem A hA).sub (mem _ (hB j))) using 1
      rw [← integral_indicator_one (hA.symmDiff (hB j))]
      apply integral_congr_ae
      filter_upwards with x
      by_cases h : x ∈ A <;> by_cases q : x ∈ B j <;> simp [I,h,q,symmDiff_def]
    have localBound (j : J) (m : Z) : 2 * w m ≤ 3 * w (D j m) + 6 * err j m := by
      have move : P (I (B j)) m = P (I A) (D j m) := by
        unfold P mFourierCoeff
        rw [← (mp (FreeGroup.of j)).integral_comp
          (R (FreeGroup.of j)).toMeasurableEquiv.measurableEmbedding]
        apply integral_congr_ae
        filter_upwards with x
        rw [char]
        have eq : I (B j) (FreeGroup.of j • x) = I A x := by
          unfold I B
          simp only [Set.indicator, (MulAction.injective (FreeGroup.of j)).mem_set_image]
        rw [eq]
      have int (s : Set X) (hs : MeasurableSet s) :
          Integrable (fun x => mFourier (-m) x • I s x) μ := by
        rw [show (fun x => mFourier (-m) x • I s x) = s.indicator (mFourier (-m)) from by
          funext x
          by_cases h : x ∈ s <;> simp [I,h]]
        exact
          ((mFourier (-m)).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _ ) (μ := μ)).indicator hs
      have sub : P (I A - I (B j)) m = P (I A) m - P (I A) (D j m) := by
        rw [← move]
        unfold P mFourierCoeff
        simp only [Pi.sub_apply, smul_sub]
        exact integral_sub (int A hA) (int _ (hB j))
      unfold w err
      rw [sub]
      clear * - j m
      generalize P (I A) m = a
      generalize P (I A) (D j m) = b
      have h : ‖a‖ ≤ ‖a-b‖ + ‖b‖ := by simpa using norm_add_le (a-b) b
      nlinarith [sq_nonneg (2 * ‖a-b‖ - ‖b‖),
        pow_le_pow_left₀ (norm_nonneg a) h 2]
    clear * - hw w0 inj localBound herr
    let d := ∑ j : J, μ.real (symmDiff A (B j))
    suffices h : μ.real A ≤ μ.real A ^ 2 + 3/4 * (μ.real A - μ.real A ^ 2) + 3 * d by
      change _ ≤ 12 * d
      linarith
    apply hasSum_le_of_sum_le hw
    intro s
    let t := s.erase 0
    let u := (Finset.univ : Finset Bool) ×ˢ t
    have hu (p : Bool × Z) (hp : p ∈ u) : p.2 ≠ 0 :=
      (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1
    have dis : Set.InjOn E ↑u := fun p hp q _ he => inj p q (hu p hp) he
    have z : 0 ∉ u.image E := by
      intro hz
      obtain ⟨p,hp,e⟩ := Finset.mem_image.mp hz
      have h := inj p (true,0) (hu p hp) (by rw [e]; change (0 : Z) = ![0, (0:ℤ) + 3 * 0]; funext i; fin_cases i <;> rfl)
      exact hu p hp (congrArg Prod.snd h)
    have images : μ.real A ^ 2 + ∑ p ∈ u, w (E p) ≤ μ.real A := by
      rw [← w0, ← Finset.sum_image dis, ← Finset.sum_insert z]
      exact sum_le_hasSum _ (fun _ _ => sq_nonneg _) hw
    have total (b : Bool) : 2 * ∑ m ∈ t, w m ≤
        3 * ∑ m ∈ t, w (E (b,m)) + 6 * d := by
      have he : ∑ m ∈ t, ∑ j : J, err j m ≤ d := by
        rw [Finset.sum_comm]
        exact Finset.sum_le_sum fun j _ => sum_le_hasSum _ (fun _ _ => sq_nonneg _) (herr j)
      refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 6)))
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro m _
      exact (localBound (L b m) m).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun j => err j m) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ (L b m))) (by norm_num)))
    have st : ∑ m ∈ s, w m ≤ μ.real A ^ 2 + ∑ m ∈ t, w m := by
      rw [← w0, ← Finset.sum_insert (Finset.notMem_erase 0 s)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (by
        intro m h
        by_cases q : m = 0
        · exact Finset.mem_insert.mpr (.inl q)
        · exact Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr ⟨q,h⟩))) (fun _ _ _ => sq_nonneg _)
    unfold u at images
    rw [Finset.sum_product, Fintype.sum_bool] at images
    linarith only [st, images, total true, total false]
  have strong : StronglyErgodic G μ := by
    refine ⟨mp, ?_⟩
    intro A hA h
    have lim := tendsto_finsetSum (f := fun j : J => fun n =>
      μ.real (symmDiff (A n) ((fun x => FreeGroup.of j • x) '' A n)))
      (a := fun _ => (0:ℝ)) (Finset.univ : Finset J) (fun j _ => h (FreeGroup.of j))
    have top := lim.const_mul (12 : ℝ)
    simp only [Finset.sum_const_zero, mul_zero] at top
    exact squeeze_zero (fun n => mul_nonneg measureReal_nonneg
      (sub_nonneg.mpr measureReal_le_one)) (fun n => gap _ (hA n)) top
  clear * - claim strong act
  have bump (x : X) (n : ℕ) (U : Set X) (ho : IsOpen U) (hu : ∀ g : G, g • x ∈ U) :
      ∃ (V : Set X) (f : X → ℝ), IsOpen V ∧ x ∈ V ∧ Measurable f ∧
        (∀ y ∈ V, f y = n) ∧ (∀ y, 0 ≤ f y ∧ f y ≤ n) ∧ (∀ y ∉ U, f y = 0) ∧
        ∀ j : J, ∀ y, dist (f y) (f (FreeGroup.of j • y)) ≤ 1 := by
    clear * - act hu ho
    induction n generalizing U with
    | zero =>
      exact ⟨univ, fun _ => 0, isOpen_univ, mem_univ _, measurable_const, by simp⟩
    | succ n ih =>
      let W := U ∩ ⋂ j : J, ((R (FreeGroup.of j)) ⁻¹' U ∩ (R (FreeGroup.of j)⁻¹) ⁻¹' U)
      have wo : IsOpen W := ho.inter (isOpen_iInter_of_finite fun j =>
        (ho.preimage (R _).continuous).inter (ho.preimage (R _).continuous))
      have wx (g : G) : g • x ∈ W := by
        refine ⟨hu g, mem_iInter.mpr fun j => ?_⟩
        constructor
        · change FreeGroup.of j • (g • x) ∈ U
          rw [← mul_smul]
          exact hu _
        · change (FreeGroup.of j)⁻¹ • (g • x) ∈ U
          rw [← mul_smul]
          exact hu _
      obtain ⟨V,f,vo,vx,fm,fv,fb,fz,fd⟩ := ih W wo wx
      let a := U.indicator (fun _ => (1 : ℝ))
      have ab (y : X) : 0 ≤ a y ∧ a y ≤ 1 := by
        by_cases h : y ∈ U <;> simp [a,h]
      refine ⟨V ∩ U,f + a,vo.inter ho,⟨vx,by simpa using hu 1⟩,
        fm.add (measurable_const.indicator ho.measurableSet),?_,?_,?_,?_⟩
      · intro y hy
        simp [a,hy.2,fv y hy.1]
      · intro y
        rw [Pi.add_apply, Nat.cast_succ]
        exact ⟨add_nonneg (fb y).1 (ab y).1, add_le_add (fb y).2 (ab y).2⟩
      · intro y hy
        simp [a,hy,fz y (fun h => hy h.1)]
      · intro j y
        let z := FreeGroup.of j • y
        have h : |f y - f z| ≤ 1 := by simpa only [Real.dist_eq] using fd j y
        have l : y ∉ U → f z = 0 := by
          intro hy
          apply fz
          intro hz
          have t : (FreeGroup.of j)⁻¹ • z ∈ U := (mem_iInter.mp hz.2 j).2
          exact hy (by simpa [z] using t)
        have r : z ∉ U → f y = 0 := fun hz => fz y (fun hy => hz (mem_iInter.mp hy.2 j).1)
        change dist (f y + a y) (f z + a z) ≤ 1
        rw [Real.dist_eq, abs_le]
        have hl := abs_le.mp h
        have fy := (fb y).1
        have fz' := (fb z).1
        by_cases hy : y ∈ U
        · by_cases hz : z ∈ U
          · simp only [a,indicator_of_mem hy,indicator_of_mem hz]
            constructor <;> linarith
          · simp only [a,indicator_of_mem hy,indicator_of_notMem hz]
            constructor <;> linarith [r hz]
        · by_cases hz : z ∈ U
          · simp only [a,indicator_of_notMem hy,indicator_of_mem hz]
            constructor <;> linarith [l hy]
          · simp only [a,indicator_of_notMem hy,indicator_of_notMem hz,add_zero]
            exact hl
  have stage (n : ℕ) (x : X) :
      ∃ (V U : Set X) (f : X → ℝ), IsOpen V ∧ x ∈ V ∧ MeasurableSet U ∧
        μ.real U ≤ 1/2 ∧ Measurable f ∧ (∀ y ∈ V, f y = 1) ∧ (∀ y ∉ U, f y = 0) ∧
        ∀ j : J, ∀ y, dist (f y) (f (FreeGroup.of j • y)) ≤ 1 / ((n:ℝ)+1) := by
    clear * - bump x n
    have : NullSingletonClass μ := by
      constructor
      intro y
      let e := measurableEquivPiIoc (0 : Fin 2 → ℝ)
      have h := measurePreserving_equivPiIoc (0 : Fin 2 → ℝ)
      change volume {y} = 0
      have hy : ({y} : Set X) = e ⁻¹' {e y} := by
        ext z
        exact e.injective.eq_iff.symm
      unfold e at hy
      rw [hy, h.measure_preimage (measurableSet_singleton _).nullMeasurableSet]
      apply le_antisymm _ bot_le
      exact (Measure.comap_apply_le Subtype.val volume
        (measurableSet_singleton (e y)).nullMeasurableSet).trans (by
          rw [Set.image_singleton, measure_singleton]; exact le_rfl)
    have null : μ (range (fun g : G => g • x)) = 0 := (countable_range _).measure_zero _
    obtain ⟨U,hu,ho,hm⟩ := (range (fun g : G => g • x)).exists_isOpen_lt_of_lt
      (μ := μ) (ENNReal.ofReal (1/2)) (by rw [null]; positivity)
    obtain ⟨V,f,vo,vx,fm,fv,_,fz,fd⟩ := bump x (n+1) U ho (fun g => hu ⟨g,rfl⟩)
    refine ⟨V,U,fun y => f y / ((n:ℝ)+1),vo,vx,ho.measurableSet,
      ENNReal.toReal_le_of_le_ofReal (by norm_num) hm.le, fm.div_const _,?_,?_,?_⟩
    · intro y hy
      dsimp only
      rw [fv y hy, Nat.cast_succ, div_self (by positivity)]
    · intro y hy
      dsimp only
      rw [fz y hy, zero_div]
    · intro j y
      dsimp only
      rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
      exact div_le_div_of_nonneg_right (by rw [← Real.dist_eq]; exact fd j y) (by positivity)
  choose V U f hv hx hu hm hf h1 h0 hd using stage
  choose s hs using fun n => isCompact_univ.elim_finite_subcover (V n) (hv n)
    (fun x _ => mem_iUnion.mpr ⟨x,hx n x⟩)
  have covers (x : X) (n : ℕ) : ∃ i : ↥(s n), x ∈ V n i := by
    obtain ⟨y,h⟩ := mem_iUnion.mp (hs n (mem_univ x))
    obtain ⟨hy,q⟩ := mem_iUnion.mp h
    exact ⟨⟨y,hy⟩,q⟩
  let S := Σ n : ℕ, ↥(s n)
  have sur : Function.Surjective (fun i : S => i.1) :=
    fun n => ⟨⟨n,(covers 0 n).choose⟩,rfl⟩
  have : Infinite S := Infinite.of_surjective _ sur
  obtain ⟨e⟩ : Nonempty (ℕ ≃ S) :=
    Cardinal.eq.mp ((Cardinal.mk_eq_aleph0 ℕ).trans (Cardinal.mk_eq_aleph0 S).symm)
  let σ (m : ℕ) := f (e m).1 (e m).2
  have along : Tendsto (fun m => (e m).1) atTop atTop := by
    clear * - e
    rw [← Nat.cofinite_eq_atTop]
    refine Tendsto.comp (f := e) (g := fun i : S => i.1)
      (Tendsto.cofinite_of_finite_preimage_singleton ?_) e.injective.tendsto_cofinite
    intro n
    apply Set.finite_coe_iff.mpr
    apply (Set.finite_range (fun j : ↥(s n) => (⟨n,j⟩ : S))).subset
    rintro ⟨m,j⟩ (h : m = n)
    subst m
    exact ⟨j,rfl⟩
  have inv (g : G) : ∀ x : X,
      Tendsto (fun m => dist (σ m x) (σ m (g • x))) atTop (𝓝 0) := by
    clear * - hd along
    induction g using FreeGroup.induction_on with
    | C1 => simp
    | of j =>
      intro x
      exact squeeze_zero (fun _ => dist_nonneg) (fun m => hd _ _ j x)
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp along)
    | inv_of j ih =>
      intro x
      have t := ih ((FreeGroup.of j)⁻¹ • x)
      apply t.congr'
      filter_upwards with m
      change dist (σ m _) (σ m (FreeGroup.of j • ((FreeGroup.of j)⁻¹ • x))) = _
      rw [smul_inv_smul, dist_comm]
    | mul g h hg hh =>
      intro x
      have t := (hh x).add (hg (h • x))
      rw [add_zero] at t
      simp only [mul_smul]
      exact squeeze_zero (fun _ => dist_nonneg)
        (fun m => dist_triangle (σ m x) (σ m (h • x)) (σ m (g • h • x))) t
  clear * - claim strong σ hf inv covers h1 h0 hm hu e
  have pairs := @claim (ULift G) _ _ (ULift X) _ (μ.map MeasurableEquiv.ulift.symm)
    (Measure.isProbabilityMeasure_map MeasurableEquiv.ulift.symm.measurable.aemeasurable)
    { smul := fun g x => ULift.up (g.down • x.down)
      one_smul := by intro x; exact congrArg ULift.up (one_smul G x.down)
      mul_smul := by intro g h x; exact congrArg ULift.up (mul_smul g.down h.down x.down) }
    (by
      constructor
      · intro g
        have h := strong.1 g.down
        refine ⟨measurable_up.comp (h.measurable.comp measurable_down), ?_⟩
        exact (Measure.map_map (μ := μ) (measurable_up.comp (h.measurable.comp measurable_down))
          measurable_up).trans ((Measure.map_map (μ := μ) measurable_up h.measurable).symm.trans
            (congrArg (Measure.map ULift.up) h.map_eq))
      · intro A hA h
        simp only [Measure.real, MeasurableEquiv.map_apply] at h ⊢
        apply strong.2 (fun n => ULift.up ⁻¹' A n) (fun n => measurable_up (hA n))
        intro g
        specialize h (ULift.up g)
        have eq (n : ℕ) : (fun x => g • x) '' (ULift.up ⁻¹' A n) =
            ULift.up ⁻¹' ((fun x => ULift.up (g • x.down)) '' A n) := by
          ext x
          constructor
          · rintro ⟨y,hy,rfl⟩
            exact ⟨ULift.up y,hy,rfl⟩
          · rintro ⟨⟨y⟩,hy,ey⟩
            exact ⟨y,hy,congrArg ULift.down ey⟩
        simp_rw [eq]
        exact h)
    (ULift ℝ) _ _ (by exact Homeomorph.ulift.isOpenMap.separableSpace_of_injective Homeomorph.ulift.injective)
    (fun m x => ULift.up (σ m x.down))
    (fun m => Homeomorph.ulift.symm.continuous.borel_measurable.comp
      ((hf (e m).1 (e m).2).comp measurable_down))
    (Eventually.of_forall (fun x g => inv g.down x.down))
  have many := Measure.ae_ae_of_ae_prod (μ := μ.map ULift.up) (ν := μ.map ULift.up) pairs
  obtain ⟨x,hx'⟩ := (ae_of_ae_map (μ := μ) measurable_up.aemeasurable many).exists
  have hx' : ∀ᵐ y ∂μ, Tendsto (fun n => dist (σ n x) (σ n y)) atTop (𝓝 0) :=
    ae_of_ae_map measurable_up.aemeasurable hx'
  choose i hi using covers x
  let r (n : ℕ) := e.symm ⟨n,i n⟩
  have ri : Function.Injective r := fun _ _ h => congrArg Sigma.fst (e.symm.injective h)
  let F (n : ℕ) := (U n (i n)).indicator (fun _ => (1 : ℝ))
  have lim : Tendsto (fun n => ∫ y, F n y ∂μ) atTop (𝓝 (∫ _ : X, (1:ℝ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (μ := μ) (F := F)
      (f := fun _ => (1:ℝ)) (fun _ => 1) ?_ (integrable_const _) ?_ ?_
    · exact fun n => (show Measurable (F n) from
        measurable_const.indicator (hu n (i n))).aestronglyMeasurable
    · intro n
      filter_upwards with y
      by_cases h : y ∈ U n (i n) <;> simp [F,h]
    · filter_upwards [hx'] with y hy
      apply tendsto_const_nhds.congr'
      filter_upwards [((hy.comp ri.nat_tendsto_atTop).eventually
        (gt_mem_nhds zero_lt_one))] with n hn
      have hy' : y ∈ U n (i n) := by
        by_contra hn'
        change dist (σ (r n) x) (σ (r n) y) < 1 at hn
        have val (z : X) : σ (r n) z = f n (i n) z :=
          congrArg (fun p : S => f p.1 p.2 z) (e.apply_symm_apply ⟨n,i n⟩)
        rw [val x, val y, h1 n (i n) x (hi n), h0 n (i n) y hn',
          Real.dist_eq, sub_zero, abs_one] at hn
        exact (lt_irrefl (1 : ℝ)) hn
      simp [F,hy']
  rw [show (∫ _ : X, (1:ℝ) ∂μ) = 1 by rw [integral_const,probReal_univ,one_smul]] at lim
  have bad : (1:ℝ) ≤ 1/2 := le_of_tendsto' lim fun n => by
    change (∫ y, F n y ∂μ) ≤ 1/2
    rw [show (∫ y, F n y ∂μ) = μ.real (U n (i n)) from integral_indicator_one (hu _ _)]
    exact hm _ _
  norm_num at bad
