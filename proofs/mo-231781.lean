import OMAStatements.S_mo_231781
import Mathlib

/-!
A fixed second argument identifies two distinct inputs. Consecutive powers are ordered by applying an order isomorphism to the initial inequality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_231781.main := by
  constructor
  · intro T U V a b f hf s hs h hinj
    obtain ⟨t, ht⟩ := h
    exact ht (hinj ((hf t s).trans (congrArg (f t) hs)))
  · intro T _ sh t ht
    apply strictMono_int_of_lt_succ
    intro n
    rw [zpow_add, zpow_one]
    exact (sh ^ n).strictMono ht
