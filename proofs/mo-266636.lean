import OMAStatements.S_mo_266636
import Mathlib

/-!
Insert the weight at the front of the exponent vector. The first face
returns the cochain, and each later face cancels the corresponding
face of the shortened cochain. In degree zero evaluate at the weight.
-/

open OMA.S_mo_266636 in
theorem OMA.solution : type_of% @OMA.S_mo_266636.main := by
  intro k _ n hn
  constructor
  · intro f hf
    funext e
    have h := congrFun hf (fun _ => n)
    have he : (fun _ : Fin 1 => n) ∘ Fin.succ = e := Subsingleton.elim _ _
    simpa [barDiff, hn, he] using h
  have homotopy (p : ℕ) (f : (Fin (p + 1) → ℤ) → k) :
      (fun e : Fin (p + 1) → ℤ =>
        barDiff n (p + 1) f (Fin.cons n e) +
        barDiff n p (fun e' => f (Fin.cons n e')) e) = f := by
    funext e
    have ht : (Fin.cons n e : Fin (p + 2) → ℤ) ∘ Fin.succ = e := by
      funext i
      simp
    have hd (i : Fin (p + 1)) :
        (Fin.cons n e : Fin (p + 2) → ℤ) ∘ i.succ.succAbove =
          Fin.cons n (e ∘ i.succAbove) := by
      funext j
      cases j using Fin.cases <;> simp
    have hl : (Fin.cons n e : Fin (p + 2) → ℤ) ∘ Fin.castSucc =
        Fin.cons n (e ∘ Fin.castSucc) := by
      funext j
      cases j using Fin.cases <;> simp
    have hlast : (Fin.cons n e : Fin (p + 2) → ℤ) (Fin.last (p + 1)) =
        e (Fin.last p) := by rw [← Fin.succ_last, Fin.cons_succ]
    have hs (i : Fin p) :
        (Fin.cons n e : Fin (p + 2) → ℤ) i.succ.castSucc = e i.castSucc :=
      by
        change (Fin.cons n e : Fin (p + 2) → ℤ) i.castSucc.succ = _
        rw [Fin.cons_succ]
    have sign (m : ℕ) (x : k) :
        (-1 : k) ^ (m + 1 + 1) * x = -((-1 : k) ^ (m + 1) * x) := by
      rw [pow_succ (-1 : k) (m + 1)]
      ring
    unfold barDiff
    rw [Fin.sum_univ_succ]
    simp only [ht, hd, hl, hlast, hs, Fin.cons_zero, Fin.cons_succ, Fin.castSucc_zero,
      Fin.val_zero, Fin.val_succ, Fin.succAbove_zero, if_true,
      sign, Finset.sum_neg_distrib]
    by_cases h : n = e 0
    · rw [if_pos h, if_pos h.symm]
      ring1
    · rw [if_neg h, if_neg (Ne.symm h)]
      ring1
  refine ⟨homotopy, ?_⟩
  intro p f hf
  refine ⟨fun e => f (Fin.cons n e), ?_⟩
  funext e
  simpa only [hf, Pi.zero_apply, zero_add] using congrFun (homotopy p f) e
