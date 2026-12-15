import OMAStatements.S_mo_275693
import Mathlib

/-!
Project the filtration onto its top level, sending lower levels to the basepoint.
Induct on the number of factors for both cell dimensions and homology,
then pass the vanishing bound through the filtration.
-/

open OMA.S_mo_275693 in
theorem OMA.solution : type_of% @OMA.S_mo_275693.main := by
  have smash (n : Nat) (H : BarrattEcclesHomology n) (p : Nat) (hp : 1 ≤ p) :
      ∀ i, i < n * p → H.H_smash p i := by
    induction p, hp using Nat.le_induction with
    | base => rw [Nat.mul_one]; exact H.base_vanish
    | succ p hp ih =>
      intro i hi
      rw [Nat.mul_succ] at hi
      apply H.kunneth_step p i hp
      · intro a b hab
        by_cases ha : a < n * p
        · exact Or.inl (ih a ha)
        · exact Or.inr (H.base_vanish b (by omega))
      · intro a b hab
        by_cases ha : a < n * p
        · exact Or.inl (ih a ha)
        · exact Or.inr (H.base_vanish b (by omega))
  have dp (n : Nat) (H : BarrattEcclesHomology n) (p i : Nat) (hp : 1 ≤ p)
      (hi : i < n * p) : H.H_Dp p i :=
    H.serre_converge p i fun s t h => H.e2_from_coeff p s t (smash n H p hp t (by omega))
  refine ⟨?_, ?_, ?_, fun n H p i hp hi => ⟨smash n H p hp i hi, dp n H p i hp hi⟩, ?_, ?_⟩
  · intro X p q hp hx z
    refine Quot.inductionOn z ?_
    rintro ⟨w, t⟩
    rcases t with _ | ⟨f, hf⟩
    · exact Quot.sound (DpRel.base w (fun _ => Perm.id p))
    · exact (hf ⟨0, hp⟩ (hx _)).elim
  · intro X p q _
    let top : DpSimplex X p q → GammaFilt X p q := fun z => ⟨⟨p, by omega⟩, z⟩
    let proj : GammaFilt X p q → DpSimplex X p q := fun a =>
      if h : a.1.val = p then h ▸ a.2 else dpPt X p q
    have low (a : GammaFilt X p q) (h : a.1.val < p) : proj a = dpPt X p q := by
      simp only [proj, dif_neg (ne_of_lt h)]
    have high (z : DpSimplex X p q) : proj (top z) = z := by simp [proj, top]
    have compat : ∀ a b, FiltQuotRel X p q a b → proj a = proj b := by
      intro a b h
      cases h with
      | collapse_lower b ha hb => exact (low _ ha).trans (low b hb).symm
      | collapse_to_top_pt ha => exact (low _ ha).trans (high _).symm
    refine ⟨Quot.lift proj compat, fun z => Quot.mk _ (top z), ?_, high⟩
    intro x
    refine Quot.inductionOn x ?_
    rintro ⟨⟨k, hk⟩, z⟩
    change Quot.mk (FiltQuotRel X p q) (top (proj ⟨⟨k, hk⟩, z⟩)) = _
    by_cases h : k = p
    · subst k
      exact congrArg (fun y => Quot.mk (FiltQuotRel X p q) (top y)) (high z)
    · have lt : k < p := by omega
      rw [low ⟨⟨k, hk⟩, z⟩ lt]
      exact (Quot.sound (FiltQuotRel.collapse_to_top_pt ⟨⟨k, hk⟩, z⟩ lt)).symm
  · intro C n p hc
    have bound (k : Nat) (e : Fin k → C.Cell) :
        n * k ≤ finSum (fun i => C.dim (e i)) := by
      induction k with
      | zero => simp [finSum]
      | succ k ih =>
        rw [finSum, Nat.mul_succ, Nat.add_comm (n * k)]
        exact Nat.add_le_add (hc _) (ih (fun i => e i.succ))
    exact ⟨bound p, fun c => le_trans (bound p c.2) (Nat.le_add_left _ _)⟩
  · intro n H F _
    have rel (p i : Nat) (hp : 1 ≤ p) (hi : i < 2 * n) : F.H_rel p i := by
      induction p, hp using Nat.le_induction with
      | base => exact F.rel_base i
      | succ p hp ih =>
        apply F.les_step p i hp ih
        apply dp n H _ _ (by omega)
        rw [Nat.mul_comm]
        exact lt_of_lt_of_le hi (Nat.mul_le_mul_right n (by omega))
    exact ⟨rel, fun i hi => F.colimit_step i (fun p hp => rel p i hp hi)⟩
  · intro n p
    refine ⟨fun _ => le_rfl, (fun _ => ()), ?_⟩
    change finSum (fun _ : Fin p => n) = n * p
    induction p with
    | zero => simp [finSum]
    | succ p ih => rw [finSum, ih, Nat.mul_succ, Nat.add_comm]
