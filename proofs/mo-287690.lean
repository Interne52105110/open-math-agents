import OMAStatements.S_mo_287690
import Mathlib

/-!
A terminating run only reads g on a finite set Q of queries, and runs are deterministic. Run
the procedure on g = 0, getting p0 and Q, and let b exceed every point of Q, |p0.2| and ε.
The function g y = max-like (y - b if y > b, else 0) vanishes on Q, so the procedure also
returns p0 on it, while g admits the exact bound ErrorBound g 1 b 0. Then p0 must satisfy the
error bound ε for g, which fails: for p0.1 ≤ 0 at x = ε + 1, for 0 < p0.1 ≤ 1 at the point
where p0.1 x + p0.2 = b + 1, and for p0.1 > 1 at a large x.
-/

open OMA.S_mo_287690 in
theorem OMA.solution : type_of% @OMA.S_mo_287690.main := by
  rintro ε hε ⟨step, hstep⟩
  have hA : ∀ (g0 : ℝ → ℝ) h p, Returns step g0 h p →
      ∃ Q : Finset ℝ, ∀ g : ℝ → ℝ, (∀ q ∈ Q, g q = g0 q) → Returns step g h p := by
    intro g0 h p hr
    induction hr with
    | done hs => exact ⟨∅, fun g _ => Returns.done hs⟩
    | @query h p q hq _ ih =>
      obtain ⟨Q, hQ⟩ := ih
      refine ⟨insert q Q, fun g hg => Returns.query hq ?_⟩
      rw [hg q (Finset.mem_insert_self q Q)]
      exact hQ g fun q' hq' => hg q' (Finset.mem_insert_of_mem hq')
  have hB : ∀ (g : ℝ → ℝ) h p p', Returns step g h p → Returns step g h p' → p = p' := by
    intro g h p p' hr
    induction hr generalizing p' with
    | done hs =>
      intro hr'
      cases hr' with
      | done hs' => exact Sum.inl.inj (hs.symm.trans hs')
      | query hq' _ => simp [hs] at hq'
    | query hq _ ih =>
      intro hr'
      cases hr' with
      | done hs' => simp [hq] at hs'
      | query hq' hr2 =>
        have e := Sum.inr.inj (hq.symm.trans hq')
        subst e
        exact ih p' hr2
  obtain ⟨p0, hr0, -⟩ := hstep (fun _ => 0)
  obtain ⟨Q, hQ⟩ := hA _ _ _ hr0
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = ∑ q ∈ Q, |q| + |p0.2| + ε + 1 := ⟨_, rfl⟩
  obtain ⟨g, hgpos, hgneg⟩ : ∃ g : ℝ → ℝ, (∀ y, b < y → g y = y - b) ∧ (∀ y, y ≤ b → g y = 0) :=
    ⟨fun y => if b < y then y - b else 0, fun y hy => if_pos hy, fun y hy => if_neg (not_lt.2 hy)⟩
  have hsum0 : 0 ≤ ∑ q ∈ Q, |q| := Finset.sum_nonneg fun q _ => abs_nonneg q
  have hg0 : ∀ q ∈ Q, g q = (fun _ : ℝ => (0 : ℝ)) q := by
    intro q hq
    apply hgneg
    have := Finset.single_le_sum (f := fun i => |i|) (fun i _ => abs_nonneg i) hq
    linarith [le_abs_self q, abs_nonneg p0.2]
  have hrg := hQ g hg0
  obtain ⟨p, hrp, hbound⟩ := hstep g
  have hpp := hB g [] p p0 hrp hrg
  subst hpp
  have hE := hbound 1 b 0 (by
    intro x hx
    rw [one_mul, hgpos (x + b) (by linarith), add_sub_cancel_right, sub_self, abs_zero])
  rcases le_or_gt p.1 0 with hc | hc
  · have h1 := hE (ε + 1) (by linarith)
    have hpe : p.1 * (ε + 1) ≤ 0 := by nlinarith
    have harg : p.1 * (ε + 1) + p.2 ≤ b := by linarith [le_abs_self p.2]
    rw [hgneg _ harg, sub_zero, abs_of_pos (by linarith)] at h1
    linarith
  · rcases le_or_gt p.1 1 with hc1 | hc1
    · have hB0 : 0 < b - p.2 + 1 := by linarith [le_abs_self p.2]
      obtain ⟨x, hx, hxc⟩ : ∃ x, 0 < x ∧ p.1 * x = b - p.2 + 1 :=
        ⟨(b - p.2 + 1) / p.1, div_pos hB0 hc,
          by linear_combination (b - p.2 + 1) * (mul_inv_cancel₀ hc.ne')⟩
      have h1 := hE x hx
      rw [hgpos _ (by linarith), hxc] at h1
      have hxB : b - p.2 + 1 ≤ x := by nlinarith
      have := le_abs_self (x - (b - p.2 + 1 + p.2 - b))
      linarith [le_abs_self p.2]
    · have hD : 0 < b + |p.2| + ε + 1 := by linarith [abs_nonneg p.2]
      obtain ⟨x, hx, hxc⟩ : ∃ x, 0 < x ∧ (p.1 - 1) * x = b + |p.2| + ε + 1 :=
        ⟨(b + |p.2| + ε + 1) / (p.1 - 1), div_pos hD (sub_pos.2 hc1),
          by linear_combination (b + |p.2| + ε + 1) * (mul_inv_cancel₀ (sub_pos.2 hc1).ne')⟩
      have h1 := hE x hx
      rw [hgpos _ (by linarith [neg_abs_le p.2])] at h1
      have := neg_le_abs (x - (p.1 * x + p.2 - b))
      linarith [neg_abs_le p.2]
