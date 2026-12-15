import OMAStatements.S_mo_303312
import Mathlib

/-!
For a continuous ring automorphism, shrink by powers of a unit and apply
Baire to the closures of images. Geometrically small corrections give an
actual preimage. Apply this to Frobenius, then descend the denominator
exponent in the Tate case and rescale into a fixed shell in the normed case.
-/

open Filter Topology Set OMA.S_mo_303312 in
theorem OMA.solution : type_of% @OMA.S_mo_303312.main := by
  classical
  have invcont (A : Type) [CommRing A] [MetricSpace A] [IsUniformAddGroup A]
      [IsTopologicalRing A] [CompleteSpace A] (f : A ≃+* A) (hf : Continuous f)
      (u : Aˣ) (hu : Tendsto (fun n : ℕ => (u : A)^n) atTop (𝓝 0)) :
      Continuous f.symm := by
    have dense (U : Set A) (hU : U ∈ 𝓝 0) : closure (f '' U) ∈ 𝓝 (0 : A) := by
      have hsub : Tendsto (fun z : A × A => z.1 - z.2) (𝓝 0 ×ˢ 𝓝 0) (𝓝 0) := by
        rw [← nhds_prod_eq]
        have h₀ : Continuous (fun z : A × A => z.1 - z.2) := continuous_fst.sub continuous_snd
        simpa only [sub_self] using h₀.tendsto (0, 0)
      obtain ⟨V, hV, W, hW, hVW⟩ := mem_prod_iff.mp (hsub hU)
      let S := f '' (V ∩ W)
      let F := fun n : ℕ => (fun x : A => f ((u : A)^n) * x) ⁻¹' closure S
      have cover : ⋃ n, F n = univ := by
        apply eq_univ_iff_forall.mpr
        intro y
        obtain ⟨x, rfl⟩ := f.surjective y
        have ht : Tendsto (fun n : ℕ => (u : A)^n * x) atTop (𝓝 0) := by
          simpa using hu.mul_const x
        obtain ⟨n, hn⟩ := (ht.eventually (inter_mem hV hW)).exists
        exact mem_iUnion.mpr ⟨n, subset_closure ⟨_, hn, map_mul f _ _⟩⟩
      obtain ⟨n, a, ha⟩ := nonempty_interior_of_iUnion_of_closed
        (f := F) (fun n => isClosed_closure.preimage (continuous_const.mul continuous_id)) cover
      let v := f ((u : A)^n)
      let w := f ((↑(u⁻¹) : A)^n)
      have hv : v * w = 1 := by simp [v, w, ← map_mul, ← mul_pow]
      have ht : Tendsto (fun x => a + w * x) (𝓝 (0 : A)) (𝓝 a) := by
        have h₀ : Continuous (fun x : A => a + w * x) := continuous_const.add (continuous_const.mul continuous_id)
        simpa only [mul_zero, add_zero] using h₀.tendsto 0
      filter_upwards [ht (mem_interior_iff_mem_nhds.mp ha)] with x hx
      have h₁ : v * (a + w * x) ∈ closure S := hx
      have h₂ : v * a ∈ closure S := (show a ∈ F n from interior_subset ha)
      have h₃ : (v * (a + w * x), v * a) ∈ closure (S ×ˢ S) := by
        rw [closure_prod_eq]
        exact ⟨h₁, h₂⟩
      let g := fun z : A × A => z.1 - z.2
      have hg : Continuous g := continuous_fst.sub continuous_snd
      have hs : g '' (S ×ˢ S) ⊆ f '' U := by
        intro z hz
        obtain ⟨⟨_, _⟩, ⟨⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩⟩, rfl⟩ := hz
        exact ⟨b - c, hVW (show (b,c) ∈ V ×ˢ W from ⟨hb.1, hc.2⟩), map_sub f b c⟩
      have h := closure_mono hs (image_closure_subset_closure_image hg ⟨_, h₃, rfl⟩)
      simpa [g, mul_add, ← mul_assoc, hv] using h
    apply continuous_of_tendsto_nhds_zero f.symm
    rw [Metric.tendsto_nhds]
    intro ε he
    let r := fun n : ℕ => ε / 4 * (1 / 2 : ℝ)^n
    have hr (n : ℕ) : 0 < r n := by unfold r; positivity
    have small (n : ℕ) : ∃ U ∈ 𝓝 (0 : A), ∀ x z : A, z ∈ U → dist x (x + z) ≤ r n := by
      have h := Metric.dist_mem_uniformity (α := A) (hr n)
      rw [uniformity_eq_comap_nhds_zero A] at h
      obtain ⟨U, hU, hsub⟩ := mem_comap.mp h
      refine ⟨U, hU, fun x z hz => le_of_lt ?_⟩
      apply hsub (a := (x, x + z))
      simpa using hz
    choose U hU hstep using small
    let D := fun n => closure (f '' U n) ∩ Metric.ball 0 (r n)
    have hD (n) : D n ∈ 𝓝 (0 : A) := inter_mem (dense _ (hU n)) (Metric.ball_mem_nhds _ (hr n))
    filter_upwards [hD 0] with y hy
    let P := fun n x => y - f x ∈ D n
    have next (n) (x) (hx : P n x) : ∃ b, P (n+1) b ∧ dist x b ≤ r n := by
      have ht : Tendsto (fun z => y - f x - z) (𝓝 (y - f x)) (𝓝 0) := by
        have h₀ : Continuous (fun z => y - f x - z) := continuous_const.sub continuous_id
        simpa only [sub_self] using h₀.tendsto (y - f x)
      obtain ⟨_, hz, z, hzu, rfl⟩ := mem_closure_iff_nhds.mp hx.1 _ (ht (hD (n+1)))
      refine ⟨x + z, ?_, hstep n x z hzu⟩
      unfold P
      rw [map_add, ← sub_sub]
      exact hz
    let b : (n : ℕ) → {x // P n x} := Nat.rec
      ⟨0, by simpa [P] using hy⟩
      (fun n x => ⟨(next n x.val x.property).choose, (next n x.val x.property).choose_spec.1⟩)
    let s := fun n => (b n).val
    have hs (n) : dist (s n) (s (n+1)) ≤ ε / 4 * (1 / 2 : ℝ)^n :=
      (next n _ (b n).property).choose_spec.2
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete
      (cauchySeq_of_le_geometric _ _ (by norm_num) hs)
    have hlim : Tendsto (fun n => y - f (s n)) atTop (𝓝 0) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => le_of_lt
        (Metric.mem_ball.mp (b n).property.2)) ?_
      simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (ε / 4)
    have eq : y = f l := sub_eq_zero.mp (tendsto_nhds_unique
      (tendsto_const_nhds.sub ((hf.tendsto l).comp hl)) hlim)
    rw [eq, f.symm_apply_apply, dist_comm]
    exact lt_of_le_of_lt (dist_le_of_le_geometric_of_tendsto₀ _ _ (by norm_num) hs hl)
      (by norm_num; linarith)
  constructor
  · intro p A _ _ _ _ _ _ _ _ hp R t h
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨ht, hn, hb⟩ := h
    have basis : (𝓝 (0 : A)).HasBasis (fun _ : ℕ => True) (tMultiple R t) :=
      ⟨fun U => ⟨fun hU => (hb U hU).imp fun _ h' => ⟨trivial, h'⟩,
        fun ⟨n, _, hs⟩ => mem_of_superset (hn n) hs⟩⟩
    have := basis.isCountablyGenerated
    have : (uniformity A).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
    let _ := UniformSpace.metricSpace A
    have htend : Tendsto (fun n : ℕ => (t : A)^n) atTop (𝓝 0) := by
      apply basis.tendsto_right_iff.mpr
      intro i _
      filter_upwards [eventually_ge_atTop i] with n hn'
      exact ⟨_, R.pow_mem ht (n-i), by dsimp only; rw [← pow_add, Nat.add_sub_of_le hn']⟩
    let f := frobeniusEquiv A p
    have hf : Continuous f.symm := invcont A f (continuous_id.pow p) t htend
    refine ⟨⟨f.symm, hf, fun a => f.apply_symm_apply a⟩, ?_⟩
    have hR : (R : Set A) ∈ 𝓝 0 := by simpa [tMultiple] using hn 0
    obtain ⟨k, hk⟩ := hb _ ((show Tendsto f.symm (𝓝 0) (𝓝 0) by
      simpa using hf.tendsto 0) hR)
    refine ⟨k+1, fun a ha => ?_⟩
    obtain ⟨N, hN⟩ := ha
    induction N using Nat.strong_induction_on with
    | h N ih =>
      by_cases hle : N ≤ k+1
      · have hm := R.mul_mem (R.pow_mem ht (k+1-N)) (hN 1)
        rwa [pow_one, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hle] at hm
      apply ih (N-1) (by omega)
      intro m
      have hge : k + N ≤ (N-1)*p := by
        have := Nat.mul_le_mul_left (N-1) hp.two_le
        omega
      let d := (N-1)*p - (k+N)
      have hm : f ((t : A)^(N-1) * a^m) ∈ tMultiple R t k := by
        refine ⟨_, R.mul_mem (hN (m*p)) (R.pow_mem ht d), ?_⟩
        change (t : A)^k * ((t : A)^N * a^(m*p) * (t : A)^d) = ((t : A)^(N-1) * a^m)^p
        rw [mul_pow, ← pow_mul, ← pow_mul, mul_right_comm ((t : A)^N),
          ← mul_assoc ((t : A)^k), ← pow_add, ← pow_add, show k + (N + d) = (N-1)*p by unfold d; omega]
      have h' : f.symm (f ((t : A)^(N-1) * a^m)) ∈ R := hk hm
      rwa [f.symm_apply_apply] at h'
  · intro p K A _ _ _ _ _ _ hp
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm K
    have hc0 : 0 < ‖c‖ := by linarith
    have hci : c⁻¹ ≠ 0 := inv_ne_zero (norm_pos_iff.mp hc0)
    let u := Units.map (algebraMap K A).toMonoidHom (Units.mk0 _ hci)
    have hu : Tendsto (fun n : ℕ => (u : A)^n) atTop (𝓝 0) := by
      have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
        (show ‖c⁻¹‖ < 1 by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hc)
      have h := ht.smul (tendsto_const_nhds (x := (1 : A)))
      simpa [u, Algebra.smul_def, -inv_pow] using h
    let f := frobeniusEquiv A p
    have hf : Continuous f.symm := invcont A f (continuous_id.pow p) u hu
    obtain ⟨δ, hd, hδ⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0)) 1 zero_lt_one
    let C := ‖c‖^p / δ
    have hC : 0 < C := by unfold C; positivity
    have est (a : A) : ‖a‖^p ≤ C * ‖a^p‖ := by
      by_cases ha : a = 0
      · simp [ha, zero_pow hp.ne_zero]
      obtain ⟨d, hd0, hlt, hle, -⟩ := rescale_to_shell hc hc0 ha
      rw [div_self hc0.ne'] at hle
      have low : δ ≤ ‖(d • a)^p‖ := by
        by_contra! h
        have h' := hδ (x := f (d • a)) (by rw [dist_zero_right]; exact h)
        rw [f.symm_apply_apply, map_zero, dist_zero_right] at h'
        exact not_lt.mpr hle h'
      rw [smul_pow, norm_smul, norm_pow] at low
      rw [norm_smul] at hlt
      apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr hd0) p)
      rw [← mul_pow, mul_left_comm _ C]
      exact (pow_le_pow_left₀ (by positivity) hlt.le p).trans
        ((div_mul_cancel₀ (‖c‖^p) hd.ne').symm.le.trans (mul_le_mul_of_nonneg_left low hC.le))
    refine ⟨⟨C, hC, est⟩, 2*C+1, fun a ha => ?_⟩
    obtain ⟨M, hM⟩ := ha
    by_contra! h
    have grow (n : ℕ) : (n : ℝ) + ‖a‖ ≤ ‖a^(p^n)‖ := by
      induction n with
      | zero => simp
      | succ n ih =>
        let x := a^(p^n)
        have hx : 2*C+1 < ‖x‖ := by unfold x; linarith [(Nat.cast_nonneg (α := ℝ) n)]
        have hsq : ‖x‖^2 ≤ C * ‖x^p‖ :=
          (pow_le_pow_right₀ (by linarith : 1 ≤ ‖x‖) hp.two_le).trans (est x)
        have hx' : ‖x‖+1 ≤ ‖x^p‖ := by
          apply le_of_mul_le_mul_left _ hC
          nlinarith
        rw [pow_succ, pow_mul, Nat.cast_succ]
        change _ ≤ ‖x^p‖
        change _ ≤ ‖x‖ at ih
        linarith
    obtain ⟨n, hn⟩ := exists_nat_gt M
    linarith [grow n, hM (p^n), norm_nonneg a]
