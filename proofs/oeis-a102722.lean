import OMAStatements.S_oeis_a102722

/-!
# Proof of OEIS A102722: `floor(Sum_{k=1..n} frac(n/k)) ~ (1 - gamma) n`

Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

Write `S(n) = Sum_{k=1..n} frac(n/k) = n H_n - D(n)` with `H_n` the harmonic number and
`D(n) = Sum_{k=1..n} floor(n/k)`. Dirichlet's hyperbola identity gives
`D(n) = 2 Sum_{k <= s} floor(n/k) - s^2` with `s = floor(sqrt n)`, hence
`n (H_n - 2 H_s) + s^2 <= S(n) <= n (H_n - 2 H_s) + s^2 + 2 s`.
Since `H_m - log m` tends to the Euler-Mascheroni constant and `s^2 <= n <= s^2 + 2 s`,
`S(n)/n` is squeezed to `1 - gamma`, and so is `floor(S(n))/n`.
-/

open OMA.S_oeis_a102722 Finset Filter Topology

/-- Dirichlet's hyperbola identity for `∑_{k ≤ n} ⌊n/k⌋`. -/
private theorem hyp (n : ℕ) :
    (∑ k ∈ Ioc 0 n, n / k) + Nat.sqrt n * Nat.sqrt n = 2 * ∑ k ∈ Ioc 0 (Nat.sqrt n), n / k := by
  set s := Nat.sqrt n with hs
  have hs1 : s * s ≤ n := Nat.sqrt_le n
  have hs2 : n < (s + 1) * (s + 1) := Nat.lt_succ_sqrt n
  have hsn : s ≤ n := Nat.sqrt_le_self n
  let F : ℕ → ℕ → ℕ := fun a b => if a * b ≤ n then 1 else 0
  have hF : ∀ a b, F a b = F b a := by
    intro a b
    simp only [F, mul_comm]
  -- `n / a` counts the `b` with `a * b ≤ n`
  have key : ∀ a, 0 < a → n / a = ∑ b ∈ Ioc 0 n, F a b := by
    intro a ha
    have h1 : (Ioc 0 n).filter (fun b => a * b ≤ n) = Ioc 0 (n / a) := by
      ext b
      simp only [mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨hb0, _⟩, hab⟩
        exact ⟨hb0, (Nat.le_div_iff_mul_le ha).2 (by rwa [mul_comm] at hab)⟩
      · rintro ⟨hb0, hb⟩
        have h2 : b * a ≤ n := (Nat.le_div_iff_mul_le ha).1 hb
        exact ⟨⟨hb0, le_trans hb (Nat.div_le_self n a)⟩, by rwa [mul_comm]⟩
    have h3 : ∑ b ∈ Ioc 0 n, F a b = ((Ioc 0 n).filter (fun b => a * b ≤ n)).card := by
      simp only [F]
      rw [Finset.card_filter]
    rw [h3, h1, Nat.card_Ioc, Nat.sub_zero]
  -- rows with `a > s`: only the columns `b ≤ s` contribute
  have hR : ∀ a ∈ Ioc s n, n / a = ∑ b ∈ Ioc 0 s, F a b := by
    intro a ha
    rw [mem_Ioc] at ha
    rw [key a (by omega), ← Finset.sum_Ioc_consecutive (fun b => F a b) (Nat.zero_le s) hsn]
    have h0 : ∑ b ∈ Ioc s n, F a b = 0 := by
      apply Finset.sum_eq_zero
      intro b hb
      rw [mem_Ioc] at hb
      have h4 : (s + 1) * (s + 1) ≤ a * b := Nat.mul_le_mul (by omega) (by omega)
      simp only [F]
      rw [if_neg (by omega)]
    rw [h0, add_zero]
  -- rows with `b ≤ s`: the columns `a ≤ s` all contribute
  have hE : ∀ b ∈ Ioc 0 s, n / b = s + ∑ a ∈ Ioc s n, F b a := by
    intro b hb
    rw [mem_Ioc] at hb
    rw [key b hb.1, ← Finset.sum_Ioc_consecutive (fun a => F b a) (Nat.zero_le s) hsn]
    have h1 : ∑ a ∈ Ioc 0 s, F b a = s := by
      have h5 : ∀ a ∈ Ioc 0 s, F b a = 1 := by
        intro a ha
        rw [mem_Ioc] at ha
        have h4 : b * a ≤ s * s := Nat.mul_le_mul hb.2 ha.2
        simp only [F]
        rw [if_pos (by omega)]
      rw [Finset.sum_congr rfl h5]
      simp
    rw [h1]
  have hD : ∑ k ∈ Ioc 0 n, n / k
      = ∑ k ∈ Ioc 0 s, n / k + ∑ b ∈ Ioc 0 s, ∑ a ∈ Ioc s n, F b a := by
    rw [← Finset.sum_Ioc_consecutive (fun k => n / k) (Nat.zero_le s) hsn]
    congr 1
    rw [Finset.sum_congr rfl hR, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    exact hF a b
  have hE' : ∑ k ∈ Ioc 0 s, n / k = s * s + ∑ b ∈ Ioc 0 s, ∑ a ∈ Ioc s n, F b a := by
    rw [Finset.sum_congr rfl hE, Finset.sum_add_distrib]
    simp
  omega

private theorem Icc_one_eq (n : ℕ) : Icc 1 n = Ioc 0 n := by
  ext k
  simp only [mem_Icc, mem_Ioc]
  omega

private theorem fract_eq (n k : ℕ) :
    Int.fract ((n : ℝ) / (k : ℝ)) = (n : ℝ) / (k : ℝ) - ((n / k : ℕ) : ℝ) := by
  have h : ⌊(n : ℝ) / (k : ℝ)⌋ = ((n / k : ℕ) : ℤ) := by
    rw [Int.floor_div_natCast, Int.floor_natCast]
    norm_cast
  rw [← Int.self_sub_floor, h]
  norm_cast

private theorem S_eq (n : ℕ) :
    ∑ k ∈ Icc 1 n, Int.fract ((n : ℝ) / (k : ℝ))
      = (n : ℝ) * ∑ k ∈ Ioc 0 n, ((k : ℝ))⁻¹ - ((∑ k ∈ Ioc 0 n, n / k : ℕ) : ℝ) := by
  rw [Icc_one_eq, Finset.mul_sum, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [fract_eq, div_eq_mul_inv]

private theorem harm_eq (n : ℕ) : ((harmonic n : ℚ) : ℝ) = ∑ k ∈ Ioc 0 n, ((k : ℝ))⁻¹ := by
  rw [harmonic_eq_sum_Icc, Icc_one_eq]
  push_cast
  rfl

private theorem E_le (n s : ℕ) :
    ((∑ k ∈ Ioc 0 s, n / k : ℕ) : ℝ) ≤ (n : ℝ) * ∑ k ∈ Ioc 0 s, ((k : ℝ))⁻¹ := by
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [← div_eq_mul_inv]
  exact Nat.cast_div_le

private theorem le_E (n s : ℕ) :
    (n : ℝ) * ∑ k ∈ Ioc 0 s, ((k : ℝ))⁻¹ - (s : ℝ) ≤ ((∑ k ∈ Ioc 0 s, n / k : ℕ) : ℝ) := by
  have hs : (s : ℝ) = ∑ k ∈ Ioc 0 s, (1 : ℝ) := by simp
  rw [Nat.cast_sum, Finset.mul_sum, hs, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [← div_eq_mul_inv]
  have h := Nat.lt_floor_add_one ((n : ℝ) / (k : ℝ))
  rw [Nat.floor_div_eq_div] at h
  linarith

/-- Two-sided bound for the sum of fractional parts. -/
private theorem S_bounds (n : ℕ) :
    (n : ℝ) * ((harmonic n : ℝ) - 2 * (harmonic (Nat.sqrt n) : ℝ))
        + (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ)
      ≤ ∑ k ∈ Icc 1 n, Int.fract ((n : ℝ) / (k : ℝ)) ∧
    ∑ k ∈ Icc 1 n, Int.fract ((n : ℝ) / (k : ℝ))
      ≤ (n : ℝ) * ((harmonic n : ℝ) - 2 * (harmonic (Nat.sqrt n) : ℝ))
        + (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) + 2 * (Nat.sqrt n : ℝ) := by
  have h1 := S_eq n
  have h2 := hyp n
  have h3 := E_le n (Nat.sqrt n)
  have h4 := le_E n (Nat.sqrt n)
  have h2' : ((∑ k ∈ Ioc 0 n, n / k : ℕ) : ℝ) + (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ)
      = 2 * ((∑ k ∈ Ioc 0 (Nat.sqrt n), n / k : ℕ) : ℝ) := by
    exact_mod_cast h2
  rw [harm_eq, harm_eq, h1]
  have e : (n : ℝ) * (∑ k ∈ Ioc 0 n, ((k : ℝ))⁻¹ - 2 * ∑ k ∈ Ioc 0 (Nat.sqrt n), ((k : ℝ))⁻¹)
      = (n : ℝ) * ∑ k ∈ Ioc 0 n, ((k : ℝ))⁻¹
        - 2 * ((n : ℝ) * ∑ k ∈ Ioc 0 (Nat.sqrt n), ((k : ℝ))⁻¹) := by ring
  rw [e]
  constructor <;> linarith

/-- The real-number bookkeeping behind the squeeze. -/
private theorem real_bounds (N t u Hn Hs Ln Ls S A : ℝ) (ht : 1 ≤ t) (hu : u * t = 1)
    (h1 : t * t ≤ N) (h2 : N ≤ t * t + 2 * t)
    (hl1 : 2 * Ls ≤ Ln) (hl2 : Ln ≤ 2 * Ls + 2 * u)
    (hlo : N * (Hn - 2 * Hs) + t * t ≤ S) (hhi : S ≤ N * (Hn - 2 * Hs) + t * t + 2 * t)
    (ha1 : A ≤ S) (ha2 : S - 1 < A) :
    (Hn - Ln) - 2 * (Hs - Ls) + 1 - 3 * u ≤ A / N ∧
      A / N ≤ (Hn - Ln) - 2 * (Hs - Ls) + 1 + 4 * u := by
  have ht0 : 0 < t := by linarith
  have hN : 0 < N := by nlinarith
  have hu0 : 0 < u := by
    by_contra h
    have h' : u ≤ 0 := not_lt.mp h
    nlinarith
  have p1 : 0 ≤ N * (Ln - 2 * Ls) := mul_nonneg hN.le (by linarith)
  have p2 : N * (Ln - 2 * Ls) ≤ N * (2 * u) := mul_le_mul_of_nonneg_left (by linarith) hN.le
  have p3 : t ≤ N * u := by
    have h3 : t * t * u ≤ N * u := mul_le_mul_of_nonneg_right h1 hu0.le
    have e : t * t * u = t := by rw [mul_assoc, mul_comm t u, hu, mul_one]
    linarith
  constructor
  · rw [le_div_iff₀ hN]
    nlinarith [p1, p2, p3]
  · rw [div_le_iff₀ hN]
    nlinarith [p1, p2, p3]

/-- Pointwise bounds on `a(n)/n` for `n ≥ 1`. -/
private theorem ratio_bounds (n : ℕ) (hn : 1 ≤ n) :
    ((harmonic n : ℝ) - Real.log (n : ℝ))
        - 2 * ((harmonic (Nat.sqrt n) : ℝ) - Real.log (Nat.sqrt n : ℝ)) + 1
        - 3 * (1 / (Nat.sqrt n : ℝ)) ≤ (a n : ℝ) / (n : ℝ) ∧
      (a n : ℝ) / (n : ℝ) ≤ ((harmonic n : ℝ) - Real.log (n : ℝ))
        - 2 * ((harmonic (Nat.sqrt n) : ℝ) - Real.log (Nat.sqrt n : ℝ)) + 1
        + 4 * (1 / (Nat.sqrt n : ℝ)) := by
  obtain ⟨hlo, hhi⟩ := S_bounds n
  have hs1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have hs2 : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have hs0 : 1 ≤ Nat.sqrt n := by
    by_contra h
    have h0 : Nat.sqrt n = 0 := by omega
    rw [h0] at hs2
    omega
  have hs3 : n ≤ Nat.sqrt n * Nat.sqrt n + 2 * Nat.sqrt n := by nlinarith
  have ht : (1 : ℝ) ≤ (Nat.sqrt n : ℝ) := by exact_mod_cast hs0
  have ht0 : (0 : ℝ) < (Nat.sqrt n : ℝ) := by linarith
  have hN0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) ≤ (n : ℝ) := by exact_mod_cast hs1
  have h2 : (n : ℝ) ≤ (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) + 2 * (Nat.sqrt n : ℝ) := by
    exact_mod_cast hs3
  have hu : 1 / (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) = 1 := by field_simp
  have hl1 : 2 * Real.log (Nat.sqrt n : ℝ) ≤ Real.log (n : ℝ) := by
    have h3 : Real.log ((Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ)) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_mul (ne_of_gt ht0) (ne_of_gt ht0)] at h3
    linarith
  have hl2 : Real.log (n : ℝ) ≤ 2 * Real.log (Nat.sqrt n : ℝ) + 2 * (1 / (Nat.sqrt n : ℝ)) := by
    have h3 : Real.log (n : ℝ)
        ≤ Real.log ((Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) + 2 * (Nat.sqrt n : ℝ)) :=
      Real.log_le_log hN0 h2
    have h4 : (Nat.sqrt n : ℝ) * (Nat.sqrt n : ℝ) + 2 * (Nat.sqrt n : ℝ)
        = (Nat.sqrt n : ℝ) * ((Nat.sqrt n : ℝ) * (1 + 2 * (1 / (Nat.sqrt n : ℝ)))) := by
      field_simp
    have h6 : (0 : ℝ) < 1 + 2 * (1 / (Nat.sqrt n : ℝ)) := by positivity
    have h5 : Real.log (1 + 2 * (1 / (Nat.sqrt n : ℝ))) ≤ 2 * (1 / (Nat.sqrt n : ℝ)) := by
      have h7 := Real.log_le_sub_one_of_pos h6
      linarith
    rw [h4, Real.log_mul (ne_of_gt ht0) (by positivity),
      Real.log_mul (ne_of_gt ht0) (ne_of_gt h6)] at h3
    linarith
  have ha1 : (a n : ℝ) ≤ ∑ k ∈ Icc 1 n, Int.fract ((n : ℝ) / (k : ℝ)) := by
    unfold a
    exact Int.floor_le _
  have ha2 : ∑ k ∈ Icc 1 n, Int.fract ((n : ℝ) / (k : ℝ)) - 1 < (a n : ℝ) := by
    unfold a
    exact Int.sub_one_lt_floor _
  exact real_bounds (n : ℝ) (Nat.sqrt n : ℝ) (1 / (Nat.sqrt n : ℝ)) (harmonic n : ℝ)
    (harmonic (Nat.sqrt n) : ℝ) (Real.log (n : ℝ)) (Real.log (Nat.sqrt n : ℝ)) _ (a n : ℝ)
    ht hu h1 h2 hl1 hl2 hlo hhi ha1 ha2

private theorem ratio_tendsto :
    Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) atTop
      (𝓝 (1 - Real.eulerMascheroniConstant)) := by
  have hγ := Real.tendsto_harmonic_sub_log
  have hsqrt : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop_atTop.2
    intro b
    exact ⟨b * b, fun n hn => Nat.le_sqrt.2 hn⟩
  have hγs : Tendsto
      (fun n : ℕ => (harmonic (Nat.sqrt n) : ℝ) - Real.log (Nat.sqrt n : ℝ)) atTop
      (𝓝 Real.eulerMascheroniConstant) := hγ.comp hsqrt
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (Nat.sqrt n : ℝ)) atTop (𝓝 0) :=
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hsqrt
  have hlo : Tendsto (fun n : ℕ => ((harmonic n : ℝ) - Real.log (n : ℝ))
        - 2 * ((harmonic (Nat.sqrt n) : ℝ) - Real.log (Nat.sqrt n : ℝ)) + 1
        - 3 * (1 / (Nat.sqrt n : ℝ))) atTop (𝓝 (1 - Real.eulerMascheroniConstant)) := by
    have h := ((hγ.sub (hγs.const_mul 2)).add_const 1).sub (hinv.const_mul 3)
    have e : Real.eulerMascheroniConstant - 2 * Real.eulerMascheroniConstant + 1 - 3 * 0
        = 1 - Real.eulerMascheroniConstant := by ring
    rw [e] at h
    exact h
  have hhi : Tendsto (fun n : ℕ => ((harmonic n : ℝ) - Real.log (n : ℝ))
        - 2 * ((harmonic (Nat.sqrt n) : ℝ) - Real.log (Nat.sqrt n : ℝ)) + 1
        + 4 * (1 / (Nat.sqrt n : ℝ))) atTop (𝓝 (1 - Real.eulerMascheroniConstant)) := by
    have h := ((hγ.sub (hγs.const_mul 2)).add_const 1).add (hinv.const_mul 4)
    have e : Real.eulerMascheroniConstant - 2 * Real.eulerMascheroniConstant + 1 + 4 * 0
        = 1 - Real.eulerMascheroniConstant := by ring
    rw [e] at h
    exact h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (ratio_bounds n hn).1
  · filter_upwards [eventually_ge_atTop 1] with n hn
    exact (ratio_bounds n hn).2

theorem OMA.solution : type_of% @OMA.S_oeis_a102722.main := by
  have hc : (1 - Real.eulerMascheroniConstant) ≠ 0 := by
    have h := Real.eulerMascheroniConstant_lt_two_thirds
    intro h0
    linarith
  apply Asymptotics.isEquivalent_of_tendsto_one
  have h := ratio_tendsto.div_const (1 - Real.eulerMascheroniConstant)
  rw [div_self hc] at h
  refine h.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [Pi.div_apply]
  field_simp

