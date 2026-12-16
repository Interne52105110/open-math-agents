import OMAStatements.S_mo_223844
import Mathlib

/-!
Use the maps sending the second coordinate to y + x^n and y^p - x^n,
raising the first coordinate to p in the former map. Both composites
are Frobenius, so the two pullbacks are bijective.
-/

open OMA.S_mo_223844 in
theorem OMA.solution : type_of% @OMA.S_mo_223844.main := by
  intro k K _ _ p n hp _ A B _ _ _ _ TA TB e
  let f := fun z : k × k => (z.1 ^ p, z.2 + z.1 ^ n)
  let g := fun z : k × k => (z.1, z.2 ^ p - z.1 ^ n)
  have sw (x : k) : (x ^ p) ^ n = (x ^ n) ^ p := by
    rw [← pow_mul, mul_comm, pow_mul]
  have af : admissible p n false true f := by
    refine ⟨Poly.pow Poly.fst p, Poly.add Poly.snd (Poly.pow Poly.fst n), ?_⟩
    intro z
    simp [locus, f, add_pow_char, sw, hp.out.ne_zero]
  have ag : admissible p n true false g := by
    refine ⟨Poly.fst, Poly.sub (Poly.pow Poly.snd p) (Poly.pow Poly.fst n), ?_⟩
    intro z
    simp [locus, g, sub_eq_zero]
  have gf : g ∘ f = fr p := by
    funext z
    simp [g, f, fr, add_pow_char, sw]
  have fg : f ∘ g = fr p := by
    funext z
    simp [g, f, fr]
  have ar (i : Bool) : admissible p n i i (fr p : k × k → k × k) := by
    refine ⟨Poly.pow Poly.fst p, Poly.pow Poly.snd p, ?_⟩
    intro z
    cases i
    · simp [locus, fr, hp.out.ne_zero]
    · simp only [locus, fr, if_true, sw z.1]
      exact (frobenius k p).injective.eq_iff
  have iso (V : Bool → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
      (T : Theory k K p n V) : Nonempty (V true ≃ₗ[K] V false) := by
    have bij (i : Bool) (u : k × k → k × k) (h : admissible p n i i u)
        (he : u = fr p) : Function.Bijective (T.pull h) := by
      subst u
      exact T.frobenius h
    have c : admissible p n false false (g ∘ f) := gf.symm ▸ ar false
    have d : admissible p n true true (f ∘ g) := fg.symm ▸ ar true
    refine ⟨LinearEquiv.ofBijective (T.pull af) ⟨?_, ?_⟩⟩
    · intro x y h
      apply (bij true _ d fg).1
      rw [← T.comp ag af d, ← T.comp ag af d, h]
    · intro y
      obtain ⟨x,h⟩ := (bij false _ c gf).2 y
      exact ⟨T.pull ag x, (T.comp af ag c x).trans h⟩
  exact ⟨((iso A TA).some.trans e.some).trans (iso B TB).some.symm⟩
