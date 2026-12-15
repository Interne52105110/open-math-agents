import OMAStatements.S_mo_216225
import Mathlib

/-!
Two distinct possible positions for a row would give a smaller such pair
by matching a predecessor in each direction. Thus nonzero column witnesses
embed even the first uncountable ordinal into the naturals.
-/

open OMA.S_mo_216225 Cardinal in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_216225.main) := by
  intro h
  have count (o : Ordinal) : Countable o.ToType := by
    obtain ⟨B, alg, D, p, w, hp, hw⟩ := h o
    have le (a : D.Domain) (x : o.ToType) : w a x ≤ p :=
      (le_iSup (w a) x).trans_eq (hw.rows a)
    have unique (x : o.ToType) :
        ∀ y, x < y → ∀ a, w a x ≠ ⊥ → w a y ≠ ⊥ → False := by
      induction x using WellFoundedLT.induction with
      | ind x ih =>
        intro y xy a ax ay
        have ex : ∃ b, w a y ⊓ w b x ≠ ⊥ := by
          by_contra! hn
          apply ay
          calc
            w a y = w a y ⊓ p := (inf_eq_left.mpr (le a y)).symm
            _ = ⊥ := by rw [← hw.columns x, inf_iSup_eq]; simp [hn]
        obtain ⟨b, hb⟩ := ex
        rw [inf_comm] at hb
        have ba := (hw.compatible hb).2.mpr xy
        have ez : ∃ z, w a x ⊓ w b z ≠ ⊥ := by
          by_contra! hn
          apply ax
          calc
            w a x = w a x ⊓ p := (inf_eq_left.mpr (le a x)).symm
            _ = ⊥ := by rw [← hw.rows b, inf_iSup_eq]; simp [hn]
        obtain ⟨z, hz⟩ := ez
        rw [inf_comm] at hz
        have zx := (hw.compatible hz).2.mp ba
        exact ih z zx x zx b (fun e => hz (by simp [e]))
          (fun e => hb (by simp [e]))
    have ex (x : o.ToType) : ∃ a, w a x ≠ ⊥ := by
      by_contra! hn
      apply hp
      rw [← hw.columns x]
      simp [hn]
    choose f hf using ex
    have inj : Function.Injective f := by
      intro x y he
      have hy : w (f x) y ≠ ⊥ := by rw [he]; exact hf y
      exact le_antisymm (le_of_not_gt (fun e => unique y x e _ hy (hf x)))
        (le_of_not_gt (fun e => unique x y e _ (hf x) hy))
    exact (Subtype.val_injective.comp inj).countable
  have hc := count (Cardinal.ord ℵ₁)
  have hl := mk_le_aleph0_iff.mpr hc
  rw [mk_ord_toType] at hl
  exact aleph0_lt_aleph_one.not_ge hl
