import OMAStatements.S_mo_356591
import Mathlib

/-!
Apply Mathlib's Vitali covering theorem `Vitali.exists_disjoint_covering_ae` to the family of
closed balls with positive radius, compact, and satisfying the doubling-type inequality. At each
point such balls exist with arbitrarily small radii, since the inequality holds frequently near
zero while small closed balls are eventually compact by local compactness.
-/

open MeasureTheory Metric Set Filter in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_356591.main := by
  intro M _ _ _ _ _ μ _ C hC
  obtain ⟨u, hu, hcount, hdisj, hμ⟩ := Vitali.exists_disjoint_covering_ae μ univ
    {p : M × ℝ | 0 < p.2 ∧ IsCompact (closedBall p.1 p.2) ∧
      μ (closedBall p.1 (3 * p.2)) ≤ C * μ (closedBall p.1 p.2)}
    C Prod.snd Prod.fst (fun p => closedBall p.1 p.2)
    (fun _ _ => Subset.rfl)
    (fun _ ha => ha.2.2)
    (fun a ha => ⟨a.1, ball_subset_interior_closedBall (mem_ball_self ha.1)⟩)
    (fun _ _ => isClosed_closedBall)
    (by
      intro x _ ε hε
      have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), IsCompact (closedBall x r) :=
        (Metric.eventually_isCompact_closedBall x).filter_mono nhdsWithin_le_nhds
      have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioo 0 ε := Ioo_mem_nhdsGT hε
      obtain ⟨r, hm, hc, hr⟩ := ((hC x).and_eventually (h1.and h2)).exists
      exact ⟨(x, r), ⟨hr.1, hc, hm⟩, hr.2.le, rfl⟩)
  exact ⟨u, hcount, fun p hp => ⟨(hu hp).1, (hu hp).2.1⟩, hdisj, hμ⟩
