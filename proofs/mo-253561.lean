import OMAStatements.S_mo_253561
import Mathlib

/-!
(1) is the Cauchy criterion in the complete space `ℝ`. (2) `f x y = y` is computable and has no
limit. (3) `f x y = max (-1) (min 1 (x * y))` is computable (exact evaluation on rational codes,
a modulus from the Lipschitz bound of the product on boxes) and tends to the sign of `x`, which is
discontinuous at `0`, hence has no modulus. (4) Evaluate `f` at `y = T (R, 2n+1)` with `R` a bound
for the rational code, and use the modulus of `f` at height `R + T (R, 3n+2)` for `g`.
-/

open Filter Topology OMA.S_mo_253561 in
theorem OMA.solution : type_of% @OMA.S_mo_253561.main := by
  have he2 : ∀ n : ℕ, err (2 * n + 1) + err (2 * n + 1) = err n := by
    intro n
    unfold err
    push_cast
    rw [← add_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have he3 : ∀ n : ℕ, err (3 * n + 2) + err (3 * n + 2) + err (3 * n + 2) = err n := by
    intro n
    unfold err
    push_cast
    rw [← add_div, ← add_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hepos : ∀ n : ℕ, 0 < err n := by
    intro n
    unfold err
    positivity
  refine ⟨fun f x => ?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨L, hL⟩ ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hL.cauchySeq ε hε
      exact ⟨N, fun y z hy hz => hN y hy z hz⟩
    · intro h
      refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
      obtain ⟨Y, hY⟩ := h ε hε
      exact ⟨Y, fun m hm n hn => hY m n hm hn⟩
  · refine ⟨fun _ y => y, ⟨⟨fun x => x.2.1, Computable.fst.comp Computable.snd, fun p q n => ?_⟩,
      ⟨fun x => x.2, Computable.snd, fun R n x x' y y' _ _ _ _ _ hy => hy⟩⟩, fun x L => ?_⟩
    · show dist (value q) (value q) ≤ err n
      rw [dist_self]
      exact (hepos n).le
    · exact not_tendsto_nhds_of_tendsto_atTop tendsto_id L
  · obtain ⟨mulC, hmulP, hmulV⟩ : ∃ mulC : QCode × QCode → QCode, Primrec mulC ∧
        ∀ p q, value (mulC (p, q)) = value p * value q :=
      ⟨fun x => (x.1.1 * x.2.1 + x.1.2.1 * x.2.2.1, x.1.1 * x.2.2.1 + x.1.2.1 * x.2.1,
          x.1.2.2 * x.2.2.2 + x.1.2.2 + x.2.2.2), by
        have hp1 : Primrec fun x : QCode × QCode => x.1.1 := Primrec.fst.comp Primrec.fst
        have hp2 : Primrec fun x : QCode × QCode => x.1.2.1 :=
          Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
        have hp3 : Primrec fun x : QCode × QCode => x.1.2.2 :=
          Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
        have hq1 : Primrec fun x : QCode × QCode => x.2.1 := Primrec.fst.comp Primrec.snd
        have hq2 : Primrec fun x : QCode × QCode => x.2.2.1 :=
          Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
        have hq3 : Primrec fun x : QCode × QCode => x.2.2.2 :=
          Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
        exact Primrec.pair
          (Primrec.nat_add.comp (Primrec.nat_mul.comp hp1 hq1) (Primrec.nat_mul.comp hp2 hq2))
          (Primrec.pair
            (Primrec.nat_add.comp (Primrec.nat_mul.comp hp1 hq2) (Primrec.nat_mul.comp hp2 hq1))
            (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hp3 hq3) hp3) hq3)),
        fun p q => by
          obtain ⟨a, b, d⟩ := p
          obtain ⟨a', b', d'⟩ := q
          simp only [value]
          push_cast
          rw [div_mul_div_comm]
          congr 1 <;> ring⟩
    obtain ⟨clC, hclP, hclV⟩ : ∃ clC : QCode → QCode, Primrec clC ∧
        ∀ q, value (clC q) = max (-1) (min 1 (value q)) :=
      ⟨fun q => if q.2.1 + q.2.2 + 1 ≤ q.1 then (1, 0, 0)
          else if q.1 + q.2.2 + 1 ≤ q.2.1 then (0, 1, 0) else q, by
        have ha : Primrec fun q : QCode => q.1 := Primrec.fst
        have hb : Primrec fun q : QCode => q.2.1 := Primrec.fst.comp Primrec.snd
        have hd : Primrec fun q : QCode => q.2.2 := Primrec.snd.comp Primrec.snd
        exact Primrec.ite
          (PrimrecRel.comp Primrec.nat_le
            (Primrec.nat_add.comp (Primrec.nat_add.comp hb hd) (Primrec.const 1)) ha)
          (Primrec.const _)
          (Primrec.ite
            (PrimrecRel.comp Primrec.nat_le
              (Primrec.nat_add.comp (Primrec.nat_add.comp ha hd) (Primrec.const 1)) hb)
            (Primrec.const _) Primrec.id),
        fun q => by
          obtain ⟨a, b, d⟩ := q
          have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
          show value (if b + d + 1 ≤ a then ((1, 0, 0) : QCode)
            else if a + d + 1 ≤ b then (0, 1, 0) else (a, b, d))
            = max (-1) (min 1 (value (a, b, d)))
          split_ifs with h1 h2
          · have h1' : ((b : ℝ) + d + 1) ≤ a := by exact_mod_cast h1
            have hv : 1 ≤ value (a, b, d) := by
              simp only [value]
              rw [le_div_iff₀ hd]
              linarith
            rw [min_eq_left hv, max_eq_right (by norm_num)]
            norm_num [value]
          · have h2' : ((a : ℝ) + d + 1) ≤ b := by exact_mod_cast h2
            have hv : value (a, b, d) ≤ -1 := by
              simp only [value]
              rw [div_le_iff₀ hd]
              linarith
            rw [min_eq_right (by linarith), max_eq_left hv]
            norm_num [value]
          · have h1' : (a : ℝ) ≤ b + d := by exact_mod_cast (by omega : a ≤ b + d)
            have h2' : (b : ℝ) ≤ a + d := by exact_mod_cast (by omega : b ≤ a + d)
            have hlo : -1 ≤ value (a, b, d) := by
              simp only [value]
              rw [le_div_iff₀ hd]
              linarith
            have hhi : value (a, b, d) ≤ 1 := by
              simp only [value]
              rw [div_le_iff₀ hd]
              linarith
            rw [min_eq_right hhi, max_eq_right hlo]⟩
    have hcl : ∀ u v : ℝ, |max (-1) (min 1 u) - max (-1) (min 1 v)| ≤ |u - v| := by
      intro u v
      calc _ ≤ max |(-1 : ℝ) - (-1)| |min 1 u - min 1 v| := abs_max_sub_max_le_max _ _ _ _
        _ ≤ max |(-1 : ℝ) - (-1)| (max |(1 : ℝ) - 1| |u - v|) :=
          max_le_max le_rfl (abs_min_sub_min_le_max _ _ _ _)
        _ = |u - v| := by
          rw [sub_self, sub_self, abs_zero, max_eq_right (abs_nonneg (u - v)),
            max_eq_right (abs_nonneg (u - v))]
    refine ⟨fun x y => max (-1) (min 1 (x * y)),
      fun x => if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0,
      ⟨⟨fun x => clC (mulC (x.1, x.2.1)),
        (hclP.comp (hmulP.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))).to_comp,
        fun p q n => ?_⟩,
       ⟨fun x => 2 * x.1 * (x.2 + 1),
        (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.fst)
          (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))).to_comp,
        fun R n x x' y y' hx _ _ hy' hdx hdy => ?_⟩⟩, fun x => ?_, ?_⟩
    · show dist (value (clC (mulC (p, q)))) (max (-1) (min 1 (value p * value q))) ≤ err n
      rw [hclV, hmulV, dist_self]
      exact (hepos n).le
    · show dist (max (-1) (min 1 (x * y))) (max (-1) (min 1 (x' * y'))) ≤ err n
      have hdx' : |x - x'| ≤ err (2 * R * (n + 1)) := hdx
      have hdy' : |y - y'| ≤ err (2 * R * (n + 1)) := hdy
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have hkey : 2 * (R : ℝ) * err (2 * R * (n + 1)) ≤ err n := by
        unfold err
        push_cast
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      have hprod : |x * y - x' * y'| ≤ R * |y - y'| + R * |x - x'| := by
        have hxy : x * y - x' * y' = x * (y - y') + y' * (x - x') := by ring
        rw [hxy]
        calc _ ≤ |x * (y - y')| + |y' * (x - x')| := abs_add_le _ _
          _ = |x| * |y - y'| + |y'| * |x - x'| := by rw [abs_mul, abs_mul]
          _ ≤ R * |y - y'| + R * |x - x'| :=
            add_le_add (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hy' (abs_nonneg _))
      rw [Real.dist_eq]
      have h1 := mul_le_mul_of_nonneg_left hdy' hR0
      have h2 := mul_le_mul_of_nonneg_left hdx' hR0
      have h3 := hcl (x * y) (x' * y')
      linarith
    · show Tendsto (fun y => max (-1) (min 1 (x * y))) atTop
        (𝓝 (if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0))
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · rw [if_neg (not_lt.mpr hx.le), if_pos hx]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (1 / -x)] with y hy
        have hxy : 1 ≤ -x * y := (div_le_iff₀' (neg_pos.mpr hx)).mp hy
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      · rw [if_neg (lt_irrefl 0), if_neg (lt_irrefl 0)]
        refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun y => ?_)
        show (0 : ℝ) = max (-1) (min 1 (0 * y))
        rw [zero_mul, min_eq_right zero_le_one, max_eq_right (by norm_num)]
      · rw [if_pos hx]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (1 / x)] with y hy
        have hxy : 1 ≤ x * y := (div_le_iff₀' hx).mp hy
        rw [min_eq_left hxy, max_eq_right (by norm_num)]
    · rintro ⟨_, m, _, hm⟩
      have he0 := hepos (m (1, 1))
      have he1 : err (m (1, 1)) ≤ 1 := by
        unfold err
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) (m (1, 1))]
      have := hm 1 1 0 (err (m (1, 1))) (by simp) (by rw [abs_of_pos he0]; exact_mod_cast he1)
        (le_of_eq (by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos he0]))
      beta_reduce at this
      rw [if_neg (lt_irrefl 0), if_neg (lt_irrefl 0), if_pos he0, Real.dist_eq, err] at this
      norm_num at this
  · rintro f g ⟨⟨af, haf, haf'⟩, ⟨mf, hmf, hmf'⟩⟩ _ ⟨T, hT, hT'⟩
    have hq : ∀ q : QCode, |value q| ≤ ((q.1 + q.2.1 : ℕ) : ℝ) := by
      intro q
      have ha : (0 : ℝ) ≤ q.1 := Nat.cast_nonneg _
      have hb : (0 : ℝ) ≤ q.2.1 := Nat.cast_nonneg _
      have hd : (0 : ℝ) ≤ q.2.2 := Nat.cast_nonneg _
      rw [value, abs_div, abs_of_pos (by positivity : (0 : ℝ) < q.2.2 + 1),
        div_le_iff₀ (by positivity), abs_le]
      push_cast
      constructor <;> nlinarith [mul_nonneg ha hd, mul_nonneg hb hd]
    have hR : Computable fun x : QCode × ℕ => x.1.1 + x.1.2.1 :=
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).to_comp
    have hN : Computable fun x : QCode × ℕ => 2 * x.2 + 1 :=
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd)
        (Primrec.const 1)).to_comp
    have hN3 : Computable fun x : ℕ × ℕ => 3 * x.2 + 2 :=
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 3) Primrec.snd)
        (Primrec.const 2)).to_comp
    refine ⟨⟨fun x => af (x.1, (T (x.1.1 + x.1.2.1, 2 * x.2 + 1), 0, 0), 2 * x.2 + 1),
      haf.comp (Computable.fst.pair (((hT.comp (hR.pair hN)).pair (Computable.const (0, 0))).pair
        hN)), fun q n => ?_⟩,
      ⟨fun x => mf (x.1 + T (x.1, 3 * x.2 + 2), 3 * x.2 + 2),
        hmf.comp ((Primrec.nat_add.to_comp.comp Computable.fst
          (hT.comp (Computable.fst.pair hN3))).pair hN3), fun R n x x' hx hx' hd => ?_⟩⟩
    · show dist (value (af (q, (T (q.1 + q.2.1, 2 * n + 1), 0, 0), 2 * n + 1))) (g (value q))
        ≤ err n
      have hv : value (T (q.1 + q.2.1, 2 * n + 1), 0, 0) = T (q.1 + q.2.1, 2 * n + 1) := by
        simp [value]
      have h1 := haf' q (T (q.1 + q.2.1, 2 * n + 1), 0, 0) (2 * n + 1)
      rw [hv] at h1
      have h2 := hT' (q.1 + q.2.1) (2 * n + 1) (value q) _ (hq q) le_rfl
      have h3 := dist_triangle (value (af (q, (T (q.1 + q.2.1, 2 * n + 1), 0, 0), 2 * n + 1)))
        (f (value q) (T (q.1 + q.2.1, 2 * n + 1))) (g (value q))
      linarith [he2 n]
    · have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have hT0 : (0 : ℝ) ≤ T (R, 3 * n + 2) := Nat.cast_nonneg _
      have hyR : |(T (R, 3 * n + 2) : ℝ)| ≤ ((R + T (R, 3 * n + 2) : ℕ) : ℝ) := by
        rw [abs_of_nonneg hT0]
        push_cast
        linarith
      have hxR : |x| ≤ ((R + T (R, 3 * n + 2) : ℕ) : ℝ) := by
        push_cast
        linarith
      have hx'R : |x'| ≤ ((R + T (R, 3 * n + 2) : ℕ) : ℝ) := by
        push_cast
        linarith
      have h1 := hT' R (3 * n + 2) x _ hx le_rfl
      have h2 := hT' R (3 * n + 2) x' _ hx' le_rfl
      have h3 := hmf' (R + T (R, 3 * n + 2)) (3 * n + 2) x x' _ _ hxR hx'R hyR hyR hd
        (by rw [dist_self]; exact (hepos _).le)
      have t1 := dist_triangle (g x) (f x (T (R, 3 * n + 2))) (g x')
      have t2 := dist_triangle (f x (T (R, 3 * n + 2))) (f x' (T (R, 3 * n + 2))) (g x')
      rw [dist_comm] at h1
      linarith [he3 n]
