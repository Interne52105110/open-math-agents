import OMAStatements.S_arxiv_2309_01170
import Mathlib

/-!
Write `p = (p1, p2, p3)`, `q = (q1, q2, q3)` and `T = ∑ (p1 i * q2 i - q1 i * p2 i)`. The
hypothesis says `q3 = p3 + 2 T`. The product `(-p) q` is `(q1 - p1, q2 - p2, 0)`, its dilation is
`(s (q1 - p1), s (q2 - p2), 0)`, and multiplying by `p` on the left gives
`(p1 + s (q1 - p1), p2 + s (q2 - p2), p3 + 2 s T)`, which is `(1 - s) p + s q`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01170.main := by
  intro n p q s _ h
  obtain ⟨p1, p2, p3⟩ := p
  obtain ⟨q1, q2, q3⟩ := q
  have h' : -p3 + q3 + 2 * ∑ i, (-p1 i * q2 i - q1 i * -p2 i) = 0 := h
  have hT : ∑ i, (-p1 i * q2 i - q1 i * -p2 i) = -∑ i, (p1 i * q2 i - q1 i * p2 i) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hS : ∑ i, (p1 i * (s * (-p2 i + q2 i)) - s * (-p1 i + q1 i) * p2 i)
      = s * ∑ i, (p1 i * q2 i - q1 i * p2 i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h'' := h'
  rw [hT] at h''
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show p1 + s • (-p1 + q1) = (1 - s) • p1 + s • q1
    funext i
    show p1 i + s * (-p1 i + q1 i) = (1 - s) * p1 i + s * q1 i
    ring
  · show p2 + s • (-p2 + q2) = (1 - s) • p2 + s • q2
    funext i
    show p2 i + s * (-p2 i + q2 i) = (1 - s) * p2 i + s * q2 i
    ring
  · show p3 + s ^ 2 * (-p3 + q3 + 2 * ∑ i, (-p1 i * q2 i - q1 i * -p2 i))
        + 2 * ∑ i, (p1 i * (s * (-p2 i + q2 i)) - s * (-p1 i + q1 i) * p2 i)
      = (1 - s) * p3 + s * q3
    rw [h', hS]
    linear_combination (-s) * h''
