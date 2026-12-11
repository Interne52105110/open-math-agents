import OMAStatements.S_arxiv_2309_00799
import Mathlib

/-!
Everything is elementary algebra. The four intersection points are found by solving two linear
equations (using `w ≠ 1` and `w ≠ -1`). The step equations are linear in `q` and give
`q.1 = forwardNumZ / forwardDen` and `q.2` as an affine function of `q.1`; substituting them the
invariance of the line ratio is a rational identity. Nonconstancy: the ratio is `w^2` at `(0,0)`
and `(4 - w^2)/3` at `(0,2)`, and these agree only when `w^2 = 1`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_00799.main := by
  intro w hw b1 b2 b3 b4
  have hw1 : w - 1 ≠ 0 := by
    intro h
    apply hw
    have h1 : w = 1 := by linear_combination h
    rw [h1, one_pow]
  have hw2 : w + 1 ≠ 0 := by
    intro h
    apply hw
    have h1 : w = -1 := by linear_combination h
    rw [h1]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    simp only [OMA.S_arxiv_2309_00799.line12, OMA.S_arxiv_2309_00799.line23,
      OMA.S_arxiv_2309_00799.line34, OMA.S_arxiv_2309_00799.line41]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨h1, h2⟩
      have hm : (w - 1) * (p.1 + 1) = 0 := by linear_combination h1 - h2
      have hz : p.1 = -1 := by
        rcases mul_eq_zero.mp hm with h | h
        · exact absurd h hw1
        · linear_combination h
      have hu : p.2 = 1 + w := by linear_combination h2 - hz
      exact Prod.ext hz hu
    · intro h
      have hz : p.1 = -1 := congrArg Prod.fst h
      have hu : p.2 = 1 + w := congrArg Prod.snd h
      exact ⟨by linear_combination hu + w * hz, by linear_combination hu + hz⟩
    · rintro ⟨h1, h2⟩
      have hm : (w + 1) * (p.1 - 1) = 0 := by linear_combination h1 - h2
      have hz : p.1 = 1 := by
        rcases mul_eq_zero.mp hm with h | h
        · exact absurd h hw2
        · linear_combination h
      have hu : p.2 = w - 1 := by linear_combination h1 - hz
      exact Prod.ext hz hu
    · intro h
      have hz : p.1 = 1 := congrArg Prod.fst h
      have hu : p.2 = w - 1 := congrArg Prod.snd h
      exact ⟨by linear_combination hu + hz, by linear_combination hu - w * hz⟩
    · rintro ⟨h1, h2⟩
      have hm : (w - 1) * (p.1 + 1) = 0 := by linear_combination h2 - h1
      have hz : p.1 = -1 := by
        rcases mul_eq_zero.mp hm with h | h
        · exact absurd h hw1
        · linear_combination h
      have hu : p.2 = -w - 1 := by linear_combination h2 + hz
      exact Prod.ext hz hu
    · intro h
      have hz : p.1 = -1 := congrArg Prod.fst h
      have hu : p.2 = -w - 1 := congrArg Prod.snd h
      exact ⟨by linear_combination hu - w * hz, by linear_combination hu - hz⟩
    · rintro ⟨h1, h2⟩
      have hm : (w + 1) * (p.1 - 1) = 0 := by linear_combination h2 - h1
      have hz : p.1 = 1 := by
        rcases mul_eq_zero.mp hm with h | h
        · exact absurd h hw2
        · linear_combination h
      have hu : p.2 = 1 - w := by linear_combination h1 + hz
      exact Prod.ext hz hu
    · intro h
      have hz : p.1 = 1 := congrArg Prod.fst h
      have hu : p.2 = 1 - w := congrArg Prod.snd h
      exact ⟨by linear_combination hu - hz, by linear_combination hu + w * hz⟩
  · simp only [OMA.S_arxiv_2309_00799.Indeterminate, OMA.S_arxiv_2309_00799.forwardDen,
      OMA.S_arxiv_2309_00799.forwardNumZ, OMA.S_arxiv_2309_00799.forwardNumU, b1, b2, b3, b4]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> ring
  · intro p q hstep hden hp hq
    obtain ⟨hs1, hs2⟩ := hstep
    simp only [OMA.S_arxiv_2309_00799.forwardDen] at hden
    obtain ⟨D, hD⟩ : ∃ D : ℂ, D = 1 - p.2 + w * p.1 - 2 * p.1 ^ 2 := ⟨_, rfl⟩
    rw [← hD] at hden
    have hq1 : q.1 = p.1 * (1 + p.2 - w * p.1) / D := by
      rw [eq_div_iff hden, hD]
      linear_combination hs1 + p.1 * hs2
    have hq2 : q.2 = p.2 + 2 * p.1 * q.1 - w * (p.1 + q.1) := by
      linear_combination hs2
    simp only [OMA.S_arxiv_2309_00799.lineRatio, OMA.S_arxiv_2309_00799.lineDen,
      OMA.S_arxiv_2309_00799.line12, OMA.S_arxiv_2309_00799.line23,
      OMA.S_arxiv_2309_00799.line34, OMA.S_arxiv_2309_00799.line41] at hp hq ⊢
    rw [div_eq_div_iff hq hp, hq2, hq1]
    field_simp
    subst hD
    ring
  · refine ⟨(0, 0), (0, 2), ?_, ?_, ?_⟩
    · simp only [OMA.S_arxiv_2309_00799.lineDen, OMA.S_arxiv_2309_00799.line23,
        OMA.S_arxiv_2309_00799.line41]
      norm_num
    · simp only [OMA.S_arxiv_2309_00799.lineDen, OMA.S_arxiv_2309_00799.line23,
        OMA.S_arxiv_2309_00799.line41]
      norm_num
    · intro h
      apply hw
      simp only [OMA.S_arxiv_2309_00799.lineRatio, OMA.S_arxiv_2309_00799.lineDen,
        OMA.S_arxiv_2309_00799.line12, OMA.S_arxiv_2309_00799.line23,
        OMA.S_arxiv_2309_00799.line34, OMA.S_arxiv_2309_00799.line41] at h
      linear_combination (3 / 4) * h
