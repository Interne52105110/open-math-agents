import OMAStatements.S_mo_459901
import Mathlib

/-!
Take the union of geometrically weighted copies of the bounded sequences,
with the ambient sup norm. Each step embeds into the next with summable
diagonal. Uniform boundedness on the next step therefore upgrades pointwise
convergence to norm convergence on the previous step. The resulting countable
family of operator norms gives the required metric.
-/

open Filter Topology OMA.S_mo_459901 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_459901.main) := by
  classical
  intro claim
  let E := BoundedContinuousFunction ℕ ℝ
  let w (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) : E :=
    BoundedContinuousFunction.ofNormedAddCommGroupDiscrete (fun i : ℕ => q ^ i) 1
      (fun i => by rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq.1 i)]
                   exact pow_le_one₀ hq.1 hq.2)
  let e (i : ℕ) : E := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun k : ℕ => if i = k then (1 : ℝ) else 0) 1 (by intro k; split <;> simp)
  have he (i : ℕ) : ‖e i‖ ≤ 1 := by
    apply (BoundedContinuousFunction.norm_le (by norm_num : (0 : ℝ) ≤ 1)).2
    intro k
    change ‖if i = k then (1 : ℝ) else 0‖ ≤ 1
    split <;> simp
  have upgrade (q : ℝ) (hq : q ∈ Set.Ico (0 : ℝ) 1)
      (G : ℕ → E →L[ℝ] ℝ) (hG : ∀ x, Tendsto (fun j => G j x) atTop (𝓝 0))
      (F : ℕ → E →L[ℝ] ℝ)
      (hF : ∀ j x, F j x = G j (w q ⟨hq.1, hq.2.le⟩ * x)) :
      Tendsto (fun j => ‖F j‖) atTop (𝓝 0) := by
    obtain ⟨C, hC⟩ := banach_steinhaus (g := G) fun x => by
      obtain ⟨c, hc⟩ := (hG x).norm.bddAbove_range
      exact ⟨c, fun j => hc ⟨j, rfl⟩⟩
    let b (j i : ℕ) := q ^ i * ‖G j (e i)‖
    have hs := summable_geometric_of_lt_one hq.1 hq.2
    have hb (j i : ℕ) : ‖b j i‖ ≤ q ^ i * C := by
      unfold b
      rw [norm_mul, norm_norm, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hq.1 i)]
      exact mul_le_mul_of_nonneg_left ((G j).le_opNorm_of_le (he i) |>.trans
        (by simpa using hC j)) (pow_nonneg hq.1 i)
    have ht : Tendsto (fun j => ∑' i, b j i) atTop (𝓝 0) := by
      have t := tendsto_tsum_of_dominated_convergence (f := b) (g := fun _ => 0)
        (hs.mul_right C) (fun i => by simpa [b] using
          ((hG (e i)).norm.const_mul (q ^ i))) (Eventually.of_forall hb)
      simpa using t
    refine squeeze_zero (fun j => norm_nonneg (F j)) (fun j => ?_) ht
    have sb := Summable.of_norm_bounded (hs.mul_right C) (hb j)
    apply (F j).opNorm_le_bound (tsum_nonneg fun i =>
      mul_nonneg (pow_nonneg hq.1 i) (norm_nonneg (G j (e i))))
    intro x
    rw [hF]
    let a (i : ℕ) := (q ^ i * x i) • e i
    have sa : Summable a := by
      refine Summable.of_norm_bounded (hs.mul_right ‖x‖) fun i => ?_
      dsimp [a]
      rw [norm_smul, norm_mul, Real.norm_eq_abs (q ^ i), abs_of_nonneg (pow_nonneg hq.1 i)]
      exact (mul_le_of_le_one_right (mul_nonneg (pow_nonneg hq.1 i) (norm_nonneg (x i))) (he i)).trans
        (mul_le_mul_of_nonneg_left (x.norm_coe_le_norm i) (pow_nonneg hq.1 i))
    have sum : HasSum a (w q ⟨hq.1, hq.2.le⟩ * x) := by
      convert sa.hasSum using 1
      ext k
      let ev : E →L[ℝ] ℝ := LinearMap.mkContinuous
        { toFun := fun y : E => y k
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl } 1
        (fun y => by simpa using y.norm_coe_le_norm k)
      change q ^ k * x k = ev (∑' i, a i)
      rw [ev.map_tsum sa, tsum_eq_single k]
      · change _ = (q ^ k * x k) * (if k = k then (1 : ℝ) else 0)
        simp
      · intro i hi
        change (q ^ i * x i) * (if i = k then (1 : ℝ) else 0) = 0
        simp [hi]
    refine (sum.mapL (G j)).norm_le_of_bounded (sb.hasSum.mul_right ‖x‖) fun i => ?_
    change ‖G j ((q ^ i * x i) • e i)‖ ≤ q ^ i * ‖G j (e i)‖ * ‖x‖
    rw [map_smul, norm_smul, norm_mul, Real.norm_eq_abs (q ^ i),
      abs_of_nonneg (pow_nonneg hq.1 i), mul_right_comm]
    exact mul_le_mul_of_nonneg_left (x.norm_coe_le_norm i)
      (mul_nonneg (pow_nonneg hq.1 i) (norm_nonneg _))
  let r (n : ℕ) : ℝ := ((n : ℝ) + 1) / (n + 2)
  have rp (n : ℕ) : 0 < r n := by unfold r; positivity
  have ru (n : ℕ) : r n ≤ 1 := by
    unfold r
    rw [div_le_iff₀ (by positivity)]
    linarith
  have ri (n : ℕ) : r n < r (n + 1) := by
    unfold r
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  let T (n : ℕ) := ContinuousLinearMap.mul ℝ E (w (r n) ⟨(rp n).le, ru n⟩)
  let q (n : ℕ) := r n / r (n + 1)
  have hq (n : ℕ) : q n ∈ Set.Ico (0 : ℝ) 1 :=
    ⟨div_nonneg (rp n).le (rp _).le, (div_lt_one (rp _)).2 (ri n)⟩
  have fac (n : ℕ) (x : E) :
      T n x = T (n + 1) (w (q n) ⟨(hq n).1, (hq n).2.le⟩ * x) := by
    ext i
    change r n ^ i * x i = r (n+1) ^ i * ((r n / r (n+1)) ^ i * x i)
    rw [← mul_assoc, ← mul_pow, mul_div_cancel₀ _ (rp _).ne']
  let S (n : ℕ) := LinearMap.range (T n).toLinearMap
  have mono : Monotone S := by
    apply monotone_nat_of_le_succ
    rintro n _ ⟨x, rfl⟩
    exact ⟨_, (fac n x).symm⟩
  let X := ⨆ n, S n
  let U (n : ℕ) : E →L[ℝ] X := (T n).codRestrict X
    (fun x => (le_iSup S n : S n ≤ X) (show T n x ∈ S n from ⟨x, rfl⟩))
  have cover (x : X) : ∃ n y, U n y = x := by
    obtain ⟨n, y, hy⟩ := (Submodule.mem_iSup_of_directed S mono.directed_le).mp x.property
    exact ⟨n, y, Subtype.ext hy⟩
  have rank : Cardinal.aleph0 < Module.rank ℝ X := by
    let I := Set.Ioo (0 : ℝ) 1
    let v (t : I) := U 0 (w t ⟨t.property.1.le, t.property.2.le⟩)
    let L : X →ₗ[ℝ] (Multiplicative ℕ → ℝ) :=
      { toFun := fun x k => x.val k.toAdd
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let m (t : I) : Multiplicative ℕ →* ℝ :=
      { toFun := fun k => (r 0 * t.val) ^ k.toAdd
        map_one' := pow_zero _
        map_mul' := fun _ _ => pow_add _ _ _ }
    have inj : Function.Injective m := by
      intro a b h
      have hh := DFunLike.congr_fun h (Multiplicative.ofAdd 1)
      change (r 0 * a.val) ^ 1 = (r 0 * b.val) ^ 1 at hh
      rw [pow_one, pow_one] at hh
      exact Subtype.ext (mul_left_cancel₀ (rp 0).ne' hh)
    have li : LinearIndependent ℝ v := by
      apply LinearIndependent.of_comp L
      have eq : L ∘ v = (fun f : Multiplicative ℕ →* ℝ => (⇑f)) ∘ m := by
        funext t k
        exact (mul_pow (r 0) t.val k.toAdd).symm
      rw [eq]
      exact (linearIndependent_monoidHom (Multiplicative ℕ) ℝ).comp m inj
    refine lt_of_lt_of_le ?_ li.cardinal_le_rank
    rw [Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)]
    exact Cardinal.aleph0_lt_continuum
  let A (f : OMA.S_mo_459901.Dual X) : ℕ → E →L[ℝ] ℝ := fun n => f.comp (U n)
  have injA : Function.Injective A := by
    intro f g h
    ext x
    obtain ⟨n, y, rfl⟩ := cover x
    exact DFunLike.congr_fun (congrFun h n) y
  let _ : MetricSpace (ℕ → E →L[ℝ] ℝ) := PiCountable.metricSpace (F := fun _ : ℕ => E →L[ℝ] ℝ)
  apply claim X rank
  refine ⟨MetricSpace.induced A injA inferInstance, ?_⟩
  intro φ ψ
  change Tendsto (fun j => dist (A (φ j)) (A ψ)) atTop (𝓝 0) ↔ _
  rw [← tendsto_iff_dist_tendsto_zero]
  refine tendsto_pi_nhds.trans ?_
  constructor
  · intro h x
    obtain ⟨n, y, rfl⟩ := cover x
    exact ((ContinuousLinearMap.apply ℝ ℝ y).continuous.tendsto _).comp (h n)
  · intro h n
    let D (k j : ℕ) := A (φ j) k - A ψ k
    have hd (k : ℕ) (x : E) : Tendsto (fun j => D k j x) atTop (𝓝 0) := by
      change Tendsto (fun j => φ j (U k x) - ψ (U k x)) atTop (𝓝 0)
      simpa only [sub_self] using (h (U k x)).sub_const (ψ (U k x))
    rw [tendsto_iff_dist_tendsto_zero]
    simp only [dist_eq_norm]
    apply upgrade (q n) (hq n) (D (n + 1)) (hd _) (D n)
    intro j x
    have eq : U n x = U (n+1) (w (q n) ⟨(hq n).1, (hq n).2.le⟩ * x) :=
      Subtype.ext (fac n x)
    change φ j (U n x) - ψ (U n x) = _
    rw [eq]
    rfl
