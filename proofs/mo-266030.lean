import OMAStatements.S_mo_266030
import Mathlib

/-!
Take `p = (v / 2, -(J v) / 2)`. Both equations are checked by linearity and `J (J x) = -x`.
Conversely let `p = (a, b)` satisfy them. The first equation gives `J a = -b` and `J b = a`. The
first component of the second one gives `J (v - a) = -b`, hence `J v = -(b + b)`; applying `J`
gives `v = a + a`, so `a = v / 2`, and then `b = -J a = -(J v) / 2`.
-/

open OMA.S_mo_266030 in
theorem OMA.solution : type_of% @OMA.S_mo_266030.main := by
  intro V _ _ J hJ L v
  refine ⟨((1 / 2 : ℝ) • (v : V), -((1 / 2 : ℝ) • J (v : V))), ⟨?_, ?_⟩, ?_⟩
  · refine Prod.ext ?_ ?_
    · show J ((1 / 2 : ℝ) • (v : V)) = -(-((1 / 2 : ℝ) • J (v : V)))
      rw [map_smul, neg_neg]
    · show J (-((1 / 2 : ℝ) • J (v : V))) = (1 / 2 : ℝ) • (v : V)
      rw [map_neg, map_smul, hJ, smul_neg, neg_neg]
  · refine Prod.ext ?_ ?_
    · show J ((v : V) - (1 / 2 : ℝ) • (v : V)) = -(-(0 - -((1 / 2 : ℝ) • J (v : V))))
      rw [map_sub, map_smul]
      module
    · show J (0 - -((1 / 2 : ℝ) • J (v : V))) = -((v : V) - (1 / 2 : ℝ) • (v : V))
      rw [zero_sub, neg_neg, map_smul, hJ]
      module
  · rintro ⟨a, b⟩ ⟨h1, h2⟩
    have h1a : J a = -b := congrArg Prod.fst h1
    have h1b : J b = a := congrArg Prod.snd h1
    have h2a : J ((v : V) - a) = -(-(0 - b)) := congrArg Prod.fst h2
    rw [map_sub, h1a] at h2a
    have h3 : J (v : V) = -(b + b) := by
      have e : J (v : V) = J (v : V) - -b - b := by abel
      rw [e, h2a]
      abel
    have h5 : J (J (v : V)) = J (-(b + b)) := by rw [h3]
    rw [hJ, map_neg, map_add, h1b] at h5
    have h4 : (v : V) = a + a := neg_inj.mp h5
    have ha : a = (1 / 2 : ℝ) • (v : V) := by
      rw [h4]
      module
    have h6 : J a = (1 / 2 : ℝ) • J (v : V) := by rw [ha, map_smul]
    have hb : b = -((1 / 2 : ℝ) • J (v : V)) := by rw [← h6, h1a, neg_neg]
    exact Prod.ext ha hb
