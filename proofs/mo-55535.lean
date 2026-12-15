import OMAStatements.S_mo_55535
import Mathlib

/-!
Dirichlet approximation and invariance of limsup under rescaling give arbitrarily
good approximations almost everywhere. At a suitable multiple of their denominator
the asserted bound would force both strict slope bounds to equal the approximant.
-/

open Filter MeasureTheory Metric OMA.S_mo_55535 in
open scoped Topology in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_55535.main) := by
  intro h
  let s (q : ℕ) := {z : ℝ | ∃ p : ℤ, (q : ℝ) * z = p}
  let r (q : ℕ) : ℝ := 1 / (q : ℝ)^2
  have hr : Tendsto r atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp tendsto_natCast_atTop_atTop)
  have hd (a : ℝ) : a ∈ limsup (fun q => thickening (r q) (s q)) atTop := by
    rw [mem_limsup_iff_frequently_mem, frequently_atTop]
    intro B
    let N := B + 1
    have hn : 0 < N := by unfold N; omega
    obtain ⟨k,hk,hkn,he⟩ := Real.exists_nat_abs_mul_sub_round_le a
      (show 0 < N^3 by positivity)
    let p := round ((k : ℝ)*a)
    let z := (p : ℝ) / k
    have hz : (k : ℝ)*z = p := mul_div_cancel₀ _ (by positivity)
    have he' : |a-z| * (k : ℝ) * ((N : ℝ)^3+1) ≤ 1 := by
      push_cast at he
      rw [← abs_of_pos (show (0:ℝ) < k by positivity), ← abs_mul, mul_sub_right_distrib, mul_comm z, hz, mul_comm a]
      exact (le_div_iff₀ (by positivity)).mp he
    have aux (q : ℕ) (hp : 0 < q) (hs : z ∈ s q)
        (hl : (q:ℝ)^2 ≤ k * (N:ℝ)^3) : a ∈ thickening (r q) (s q) := by
      refine mem_thickening_iff.mpr ⟨z,hs,?_⟩
      unfold r
      rw [Real.dist_eq, div_eq_mul_inv]
      change |a-z| < 1 * ((q:ℝ)^2)⁻¹
      rw [← div_eq_mul_inv, lt_div_iff₀ (by positivity)]
      rcases (abs_nonneg (a-z)).eq_or_lt with heq|hlt
      · rw [← heq, zero_mul]; norm_num
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left
        (show (q:ℝ)^2 < k * ((N:ℝ)^3+1) by linarith [(show (0:ℝ) < k by positivity)]) hlt)
        (by rwa [← mul_assoc])
    by_cases hkb : B ≤ k
    · refine ⟨k,hkb,aux k hk ⟨p,hz⟩ ?_⟩
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hkn) (by positivity)
    · have hq : B ≤ N*k := by exact le_trans (show B ≤ N by unfold N; omega) (Nat.le_mul_of_pos_right _ hk)
      refine ⟨N*k,hq,aux (N*k) (by positivity) ⟨(N:ℤ)*p,?_⟩ ?_⟩
      · push_cast
        rw [mul_assoc,hz]
      · push_cast
        have hle : (k:ℝ) ≤ N := by exact_mod_cast (show k ≤ N by unfold N; omega)
        calc
          _ = ((N:ℝ)^2*k)*k := by ring
          _ ≤ ((N:ℝ)^2*k)*N := mul_le_mul_of_nonneg_left hle (by positivity)
          _ = _ := by ring
  have ha : ∀ᵐ a : ℝ, ∀ M : ℕ, 0 < M →
      ∃ᶠ q in atTop, a ∈ thickening (r M * r q) (s q) := by
    rw [ae_all_iff]
    intro M
    by_cases hm : 0 < M
    · have hs := blimsup_thickening_mul_ae_eq (volume : Measure ℝ) (fun _ => True) s
        (show 0 < r M by unfold r; positivity) r hr
      rw [blimsup_true, blimsup_true] at hs
      filter_upwards [hs] with a he _
      rw [← mem_limsup_iff_frequently_mem]
      exact Eq.mp he.symm (hd a)
    · exact Eventually.of_forall fun _ h' => (hm h').elim
  obtain ⟨a,ha',hb⟩ := (ha.and (Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume) h)).exists
  obtain ⟨b,hb⟩ := hb.exists
  change (fun n => f n a b) =O[atTop] (fun n : ℕ => (1:ℝ) / (n:ℝ)^2) at hb
  obtain ⟨C,hC⟩ := hb.bound
  obtain ⟨M,hM⟩ := exists_nat_gt (|C|+2)
  have hm : 0 < M := by exact_mod_cast (show (0:ℝ) < M by linarith [abs_nonneg C])
  obtain ⟨B,hB⟩ := eventually_atTop.1 hC
  obtain ⟨q,hq,hz⟩ := frequently_atTop.1 (ha' M hm) (B+2)
  obtain ⟨z,⟨p,hp⟩,hz⟩ := mem_thickening_iff.mp hz
  let n := M*q
  have hqn : q ≤ n := Nat.le_mul_of_pos_left _ hm
  have hq0 : 0 < q := by omega
  have hn : 0 < n := by omega
  have hn' : (n:ℝ) = M*(q:ℝ) := by simp [n]
  have hz' : |a-z| < 1/(n:ℝ)^2 := by
    rw [Real.dist_eq] at hz
    rw [hn',mul_pow,← one_mul (1:ℝ), ← div_mul_div_comm]
    exact hz
  have H := hB n (by omega)
  simp only [Real.norm_eq_abs, abs_of_pos (show 0 < 1/(n:ℝ)^2 by positivity)] at H
  have hne : (pairs n).Nonempty := ⟨(1,2),by simp [pairs]; omega⟩
  rw [f,dif_pos hne] at H
  obtain ⟨i,hi,hu⟩ := Finset.exists_mem_eq_inf' hne (upper a b)
  obtain ⟨j,hj,hl⟩ := Finset.exists_mem_eq_sup' hne (lower a b)
  rw [hu,hl] at H
  have bounds (t : ℕ × ℕ) (ht : t ∈ pairs n) : lower a b t < a ∧ a < upper a b t := by
    have ht' : (t.1:ℝ) < t.2 := by exact_mod_cast (Finset.mem_filter.mp ht).2
    have h1 := round_eq_iff.mp (rfl : round ((t.1:ℝ)*a+b) = _)
    have h2 := round_eq_iff.mp (rfl : round ((t.2:ℝ)*a+b) = _)
    unfold lower upper
    rw [div_lt_iff₀ (sub_pos.mpr ht'),lt_div_iff₀ (sub_pos.mpr ht')]
    push_cast
    constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]
  have hU := (bounds i hi).2
  have hL := (bounds j hj).1
  have force (x : ℝ) (t : ℕ × ℕ) (ht : t ∈ pairs n) (w : ℤ)
      (hx : x = (w:ℝ) / ((t.2:ℝ)-t.1)) (hxl : lower a b j ≤ x) (hxu : x ≤ upper a b i) :
      x = z := by
    let d : ℤ := (t.2:ℤ)-t.1
    have hd0 : (0:ℝ) < d := by unfold d; push_cast; exact sub_pos.mpr (by exact_mod_cast (Finset.mem_filter.mp ht).2)
    have hdn : (d:ℝ) ≤ n := by
      have ht2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2).2
      unfold d
      push_cast
      exact (sub_le_self _ (by positivity)).trans (by exact_mod_cast ht2)
    have hw : x * (d:ℝ) = w := by
      apply (eq_div_iff hd0.ne').mp
      unfold d
      push_cast
      exact hx
    have hsmall : |x-z| < (M:ℝ) * (1/(n:ℝ)^2) := by
      rw [abs_lt] at hz' ⊢
      have hc := mul_lt_mul_of_pos_right (show C+1 < (M:ℝ) by linarith [le_abs_self C])
        (show 0 < 1/(n:ℝ)^2 by positivity)
      constructor <;> linarith only [hz'.1,hz'.2,hc,hxl,hxu,hU,hL,H,le_abs_self (upper a b i - lower a b j)]
    have he : |((w*(q:ℤ)-p*d : ℤ):ℝ)| < 1 := by
      push_cast
      rw [← hw, ← hp, show x * (d:ℝ) * q - (q:ℝ)*z*d = (x-z)*d*q by ring,
        abs_mul,abs_mul,abs_of_pos hd0,abs_of_pos (show (0:ℝ) < q by positivity)]
      calc
        _ ≤ |x-z| * n * q := by gcongr
        _ < (M:ℝ) * (1/(n:ℝ)^2) * n * q := by gcongr
        _ = 1 := by rw [hn']; field_simp
    have he' : |w*(q:ℤ)-p*d| < 1 := by exact_mod_cast he
    have he'' : w*(q:ℤ) = p*d := by rw [abs_lt] at he'; omega
    have heq : (w:ℝ)*q = (p:ℝ)*d := by exact_mod_cast he''
    rw [← hw,← hp] at heq
    apply mul_right_cancel₀ (show (d:ℝ)*q ≠ 0 by positivity)
    linear_combination heq
  have eu := force _ i hi (round ((i.2:ℝ)*a+b) - round ((i.1:ℝ)*a+b) + 1)
    (by simp [upper]) (hL.trans hU).le le_rfl
  have el := force _ j hj (round ((j.2:ℝ)*a+b) - round ((j.1:ℝ)*a+b) - 1)
    (by simp [lower]) le_rfl (hL.trans hU).le
  exact (hL.trans hU).ne (el.trans eu.symm)
