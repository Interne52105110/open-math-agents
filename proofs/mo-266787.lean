import OMAStatements.S_mo_266787
import Mathlib

/-!
At a successor cardinal the supremum has a largest term. A strong limit would bound the supremum by itself.
-/

open Cardinal in
theorem OMA.solution : type_of% @OMA.S_mo_266787.main := by
  intro h
  constructor
  · intro μ hm
    exact (powerlt_succ (a := 2) (b := μ) (by norm_num)).symm.trans
      (h _ (hm.trans_lt (Order.lt_succ μ)) (isRegular_succ hm))
  · rintro ⟨κ, hk, hr, hl⟩
    apply (Order.lt_succ κ).not_ge
    rw [← h κ hk hr]
    exact powerlt_le.mpr fun μ hμ => (hl μ hμ).le
