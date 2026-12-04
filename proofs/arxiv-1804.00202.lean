import OMAStatements.S_arxiv_1804_00202
import Mathlib

/-!
With p = 1 + αβ - 2s > 1 the p-series converges. Writing coupling n * z n = a n * b n with
a n = sqrt (index n ^ (-p)) and b n = sqrt (bathWeight s n) * z n, we have a n ^ 2 = index n ^ (-p)
and b n ^ 2 = bathWeight s n * z n ^ 2, so |a b| ≤ a ^ 2 + b ^ 2 gives absolute summability,
and the finite Cauchy-Schwarz inequality passes to the limit.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_00202.main := by
  intro α β s hα hβ hs hsab z hz
  have hidx : ∀ n, 0 < OMA.S_arxiv_1804_00202.index n := fun n => by
    unfold OMA.S_arxiv_1804_00202.index
    positivity
  have hbw : ∀ n, 0 ≤ OMA.S_arxiv_1804_00202.bathWeight s n := fun n => by
    unfold OMA.S_arxiv_1804_00202.bathWeight
    exact Real.rpow_nonneg (hidx n).le _
  have h1 : Summable (fun n => OMA.S_arxiv_1804_00202.index n ^ (-(1 + α * β - 2 * s))) := by
    have h := (Real.summable_nat_rpow (p := -(1 + α * β - 2 * s))).2 (by nlinarith)
    rw [← summable_nat_add_iff 1] at h
    exact h.congr fun n => by
      show ((n + 1 : ℕ) : ℝ) ^ (-(1 + α * β - 2 * s)) = _
      rw [OMA.S_arxiv_1804_00202.index, Nat.cast_add_one]
  have hab : ∀ n, OMA.S_arxiv_1804_00202.coupling α β n * z n =
      √(OMA.S_arxiv_1804_00202.index n ^ (-(1 + α * β - 2 * s))) *
        (√(OMA.S_arxiv_1804_00202.bathWeight s n) * z n) := by
    intro n
    have e : OMA.S_arxiv_1804_00202.index n ^ (-(1 + α * β)) =
        OMA.S_arxiv_1804_00202.index n ^ (-(1 + α * β - 2 * s)) *
          OMA.S_arxiv_1804_00202.bathWeight s n := by
      rw [OMA.S_arxiv_1804_00202.bathWeight, ← Real.rpow_add (hidx n)]
      congr 1
      ring
    rw [OMA.S_arxiv_1804_00202.coupling, e, Real.sqrt_mul (Real.rpow_nonneg (hidx n).le _),
      mul_assoc]
  have ha2 : ∀ n, √(OMA.S_arxiv_1804_00202.index n ^ (-(1 + α * β - 2 * s))) ^ 2 =
      OMA.S_arxiv_1804_00202.index n ^ (-(1 + α * β - 2 * s)) :=
    fun n => Real.sq_sqrt (Real.rpow_nonneg (hidx n).le _)
  have hb2 : ∀ n, (√(OMA.S_arxiv_1804_00202.bathWeight s n) * z n) ^ 2 =
      OMA.S_arxiv_1804_00202.bathWeight s n * z n ^ 2 := fun n => by
    rw [mul_pow, Real.sq_sqrt (hbw n)]
  have key : ∀ x y : ℝ, |x * y| ≤ x ^ 2 + y ^ 2 := fun x y =>
    abs_le.2 ⟨by nlinarith [sq_nonneg (x + y), sq_nonneg x, sq_nonneg y],
      by nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y]⟩
  have h2 : Summable (fun n => |OMA.S_arxiv_1804_00202.coupling α β n * z n|) := by
    refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) (h1.add hz)
    have h := key (√(OMA.S_arxiv_1804_00202.index n ^ (-(1 + α * β - 2 * s))))
      (√(OMA.S_arxiv_1804_00202.bathWeight s n) * z n)
    rw [ha2, hb2] at h
    rw [hab n]
    exact h
  refine ⟨h1, h2, ?_⟩
  have hcs : ∀ N, (∑ i ∈ Finset.range N, OMA.S_arxiv_1804_00202.coupling α β i * z i) ^ 2 ≤
      (∑' n, OMA.S_arxiv_1804_00202.index n ^ (-(1 + α * β - 2 * s))) *
        (∑' n, OMA.S_arxiv_1804_00202.bathWeight s n * z n ^ 2) := by
    intro N
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun n => √(OMA.S_arxiv_1804_00202.index n ^ (-(1 + α * β - 2 * s))))
      (fun n => √(OMA.S_arxiv_1804_00202.bathWeight s n) * z n)
    simp only [ha2, hb2, ← hab] at h
    refine h.trans (mul_le_mul ?_ ?_ ?_ ?_)
    · exact h1.sum_le_tsum _ (fun i _ => Real.rpow_nonneg (hidx i).le _)
    · exact hz.sum_le_tsum _ (fun i _ => mul_nonneg (hbw i) (sq_nonneg _))
    · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hbw i) (sq_nonneg _))
    · exact tsum_nonneg (fun i => Real.rpow_nonneg (hidx i).le _)
  exact le_of_tendsto' ((h2.of_abs.hasSum.tendsto_sum_nat).pow 2) hcs
