import OMAStatements.S_mo_291249
import Mathlib

/-!
Field identities by ring, the incidence chart by dividing by a nonzero coordinate,
the degree test by a sign argument, and the change of coordinates (u,v) = (a-b,b).
-/

theorem OMA.solution : type_of% @OMA.S_mo_291249.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K _ s t q z l m
    refine ⟨?_, ?_, ?_⟩
    · rw [show l*s*(m*q) = l*m*(s*q) by grind, show l*t*(m*q) = l*m*(t*q) by grind]
    · grind
    · grind
  · intro K _ s t x y hst
    constructor
    · intro h
      rcases hst with hs | ht
      · refine ⟨x/s, ⟨?_, ?_⟩, ?_⟩
        · grind
        · grind
        · rintro r ⟨hr1, -⟩
          grind
      · refine ⟨y/t, ⟨?_, ?_⟩, ?_⟩
        · grind
        · grind
        · rintro r ⟨-, hr2⟩
          grind
    · rintro ⟨q, ⟨h1, h2⟩, -⟩
      grind
  · rintro ⟨n, k, e, f, hn, he, hf, h1, h2⟩
    have h1' : n * (0 - 1) = k * e := h1
    have h2' : n * 1 = k * f := h2
    rcases le_or_gt k 0 with hk | hk
    · nlinarith [mul_nonneg (neg_nonneg.mpr hk) hf]
    · nlinarith [mul_nonneg hk.le he]
  · intro a b
    refine ⟨a - b, b, by simp, ?_⟩
    rintro i j h
    simp only [Prod.mk.injEq] at h ⊢
    omega
