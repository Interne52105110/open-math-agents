import OMAStatements.S_mo_244240
import Mathlib

/-!
Write r = |q| and P = |p|^2. If E < 0, on the level set (P/2 - E) r = 1, hence r <= 1/(-E), and
l^2 <= r^2 P = 2 r + 2 E r^2 <= 2 r, hence r >= l^2/2 > 0 and P <= 4/l^2: the level set is bounded,
and it equals the closed set {r >= l^2/2, (P/2 - E) r = 1, L = l}. If E >= 0, the points
q = (r, 0), p = (sqrt(2(E + 1/r) - (l/r)^2), l/r) lie on the level set for all large r, so the
level set is unbounded, hence not compact.
-/

theorem OMA.solution : type_of% @OMA.S_mo_244240.main := by
  intro E l hl
  have hl2 : 0 < l ^ 2 := by positivity
  constructor
  · intro hK
    by_contra hE
    rw [not_lt] at hE
    obtain ⟨M, hM⟩ := (hK.image continuous_fst).bddAbove
    obtain ⟨r, hr1, hr2⟩ : ∃ r : ℝ, M < r ∧ l ^ 2 / 2 + 1 ≤ r :=
      ⟨max (M + 1) (l ^ 2 / 2 + 1), lt_of_lt_of_le (lt_add_one M) (le_max_left _ _),
        le_max_right _ _⟩
    have hr : 0 < r := by linarith
    have hs : l ^ 2 * (1 / r) ≤ 2 := by
      rw [mul_one_div, div_le_iff₀ hr]
      linarith
    have e : 2 * (E + 1 / r) - (l / r) ^ 2 = 2 * E + (1 / r) * (2 - l ^ 2 * (1 / r)) := by ring
    have hd : 0 ≤ 2 * (E + 1 / r) - (l / r) ^ 2 := by
      rw [e]
      exact add_nonneg (by linarith) (mul_nonneg (one_div_nonneg.2 hr.le) (by linarith))
    have hsr : Real.sqrt (r ^ 2 + (0 : ℝ) ^ 2) = r := by
      rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr.le]
    have hz : (r, (0 : ℝ), Real.sqrt (2 * (E + 1 / r) - (l / r) ^ 2), l / r) ∈
        OMA.S_mo_244240.levelSet E l := by
      refine ⟨Or.inl hr.ne', ?_, ?_⟩
      · show (Real.sqrt (2 * (E + 1 / r) - (l / r) ^ 2) ^ 2 + (l / r) ^ 2) / 2 -
          1 / Real.sqrt (r ^ 2 + (0 : ℝ) ^ 2) = E
        rw [Real.sq_sqrt hd, hsr]
        ring
      · show r * (l / r) - 0 * Real.sqrt (2 * (E + 1 / r) - (l / r) ^ 2) = l
        rw [zero_mul, sub_zero, mul_div_cancel₀ l hr.ne']
    have h4 : r ≤ M := hM (Set.mem_image_of_mem Prod.fst hz)
    linarith
  · intro hE
    have hfact : ∀ q1 q2 p1 p2 : ℝ, (q1, q2, p1, p2) ∈ OMA.S_mo_244240.levelSet E l →
        0 < Real.sqrt (q1 ^ 2 + q2 ^ 2) ∧
        ((p1 ^ 2 + p2 ^ 2) / 2 - E) * Real.sqrt (q1 ^ 2 + q2 ^ 2) = 1 ∧
        l ^ 2 / 2 ≤ Real.sqrt (q1 ^ 2 + q2 ^ 2) := by
      rintro q1 q2 p1 p2 ⟨hq, hEn, hL⟩
      dsimp only at hq hEn hL
      have hpos : 0 < q1 ^ 2 + q2 ^ 2 := by
        rcases hq with h | h <;> positivity
      have hr : 0 < Real.sqrt (q1 ^ 2 + q2 ^ 2) := Real.sqrt_pos.2 hpos
      have hrr : Real.sqrt (q1 ^ 2 + q2 ^ 2) ^ 2 = q1 ^ 2 + q2 ^ 2 := Real.sq_sqrt hpos.le
      obtain ⟨r, hrdef⟩ : ∃ r, r = Real.sqrt (q1 ^ 2 + q2 ^ 2) := ⟨_, rfl⟩
      rw [← hrdef] at hr hrr hEn ⊢
      have h1 : (p1 ^ 2 + p2 ^ 2) / 2 - E = 1 / r := by linarith
      have h2 : ((p1 ^ 2 + p2 ^ 2) / 2 - E) * r = 1 := by
        rw [h1, one_div, inv_mul_cancel₀ hr.ne']
      refine ⟨hr, h2, ?_⟩
      have h3 : l ^ 2 ≤ r ^ 2 * (p1 ^ 2 + p2 ^ 2) := by
        rw [hrr, ← hL]
        nlinarith [sq_nonneg (q1 * p1 + q2 * p2)]
      have h4 : r ^ 2 * (p1 ^ 2 + p2 ^ 2) = 2 * r + 2 * E * r ^ 2 := by
        linear_combination 2 * r * h2
      have h5 : E * r ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hE.le (sq_nonneg r)
      linarith
    have hS : OMA.S_mo_244240.levelSet E l =
        {z : ℝ × ℝ × ℝ × ℝ | l ^ 2 / 2 ≤ Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2)} ∩
        ({z : ℝ × ℝ × ℝ × ℝ | ((z.2.2.1 ^ 2 + z.2.2.2 ^ 2) / 2 - E) *
            Real.sqrt (z.1 ^ 2 + z.2.1 ^ 2) = 1} ∩
          {z : ℝ × ℝ × ℝ × ℝ | z.1 * z.2.2.2 - z.2.1 * z.2.2.1 = l}) := by
      ext ⟨q1, q2, p1, p2⟩
      constructor
      · intro hz
        obtain ⟨-, h2, h3⟩ := hfact q1 q2 p1 p2 hz
        exact ⟨h3, h2, hz.2.2⟩
      · rintro ⟨h1, h2, h3⟩
        have h1' : l ^ 2 / 2 ≤ Real.sqrt (q1 ^ 2 + q2 ^ 2) := h1
        have h2' : ((p1 ^ 2 + p2 ^ 2) / 2 - E) * Real.sqrt (q1 ^ 2 + q2 ^ 2) = 1 := h2
        have hr : 0 < Real.sqrt (q1 ^ 2 + q2 ^ 2) := by linarith
        refine ⟨?_, ?_, h3⟩
        · show q1 ≠ 0 ∨ q2 ≠ 0
          by_contra hcon
          have hq1 : q1 = 0 := by
            by_contra h
            exact hcon (Or.inl h)
          have hq2 : q2 = 0 := by
            by_contra h
            exact hcon (Or.inr h)
          have h0 : Real.sqrt (q1 ^ 2 + q2 ^ 2) = 0 := by
            rw [hq1, hq2]
            simp
          linarith
        · show (p1 ^ 2 + p2 ^ 2) / 2 - 1 / Real.sqrt (q1 ^ 2 + q2 ^ 2) = E
          have h5 := eq_div_of_mul_eq hr.ne' h2'
          linarith
    have hclosed : IsClosed (OMA.S_mo_244240.levelSet E l) := by
      rw [hS]
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter
        ((isClosed_eq (by fun_prop) (by fun_prop)).inter
          (isClosed_eq (by fun_prop) (by fun_prop)))
    have hsub : OMA.S_mo_244240.levelSet E l ⊆
        Set.Icc (-(1 / (-E)), -(1 / (-E)), -Real.sqrt (4 / l ^ 2), -Real.sqrt (4 / l ^ 2))
          (1 / (-E), 1 / (-E), Real.sqrt (4 / l ^ 2), Real.sqrt (4 / l ^ 2)) := by
      rintro ⟨q1, q2, p1, p2⟩ hz
      obtain ⟨hr, h2, h3⟩ := hfact q1 q2 p1 p2 hz
      obtain ⟨r, hrdef⟩ : ∃ r, r = Real.sqrt (q1 ^ 2 + q2 ^ 2) := ⟨_, rfl⟩
      have hq1 : |q1| ≤ r := by
        rw [hrdef]
        exact Real.abs_le_sqrt (by linarith [sq_nonneg q2])
      have hq2 : |q2| ≤ r := by
        rw [hrdef]
        exact Real.abs_le_sqrt (by linarith [sq_nonneg q1])
      rw [← hrdef] at hr h2 h3
      have hP : 0 ≤ p1 ^ 2 + p2 ^ 2 := by positivity
      have hrA : r ≤ 1 / (-E) := by
        rw [le_div_iff₀ (by linarith)]
        nlinarith [mul_nonneg hP hr.le]
      have hPB : p1 ^ 2 + p2 ^ 2 ≤ 4 / l ^ 2 := by
        rw [le_div_iff₀ hl2]
        nlinarith [mul_le_mul_of_nonneg_left h3 hP, mul_nonpos_of_nonpos_of_nonneg hE.le hr.le]
      have hp1 : |p1| ≤ Real.sqrt (4 / l ^ 2) := Real.abs_le_sqrt (by linarith [sq_nonneg p2])
      have hp2 : |p2| ≤ Real.sqrt (4 / l ^ 2) := Real.abs_le_sqrt (by linarith [sq_nonneg p1])
      have a1 := abs_le.1 (hq1.trans hrA)
      have a2 := abs_le.1 (hq2.trans hrA)
      have a3 := abs_le.1 hp1
      have a4 := abs_le.1 hp2
      exact ⟨⟨a1.1, a2.1, a3.1, a4.1⟩, ⟨a1.2, a2.2, a3.2, a4.2⟩⟩
    exact IsCompact.of_isClosed_subset isCompact_Icc hclosed hsub
