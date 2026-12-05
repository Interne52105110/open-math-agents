import OMAStatements.S_mo_273758
import Mathlib

/-!
If ξ is a cyclic and separating vector then so is -ξ (since π(-a)(-ξ) = π a ξ), so uniqueness
forces ξ = -ξ, i.e. ξ = 0. Then the orbit is {0}, which is closed, so density gives that H is
trivial, and separation gives a = 0 for every a. Conversely, when A and H are trivial, 0 is the
unique cyclic separating vector.
-/

theorem OMA.solution : type_of% @OMA.S_mo_273758.main := by
  intro A H _ _ _ _ π
  constructor
  · rintro ⟨ξ, ⟨hd, hs⟩, huniq⟩
    have hneg : OMA.S_mo_273758.CyclicSeparating π.toAlgHom (-ξ) := by
      refine ⟨hd.mono ?_, fun a ha => hs a ?_⟩
      · rintro _ ⟨a, rfl⟩
        refine ⟨-a, ?_⟩
        simp
      · simpa using ha
    have h := huniq _ hneg
    have h2 : (2 : ℂ) • ξ = 0 := by
      rw [two_smul]
      nth_rw 2 [← h]
      exact add_neg_cancel ξ
    have h0 : ξ = 0 := (smul_eq_zero.mp h2).resolve_left two_ne_zero
    subst h0
    refine ⟨⟨fun a b => ?_⟩, ⟨fun x y => ?_⟩⟩
    · rw [hs a (by simp), hs b (by simp)]
    · have hsub : Set.range (fun a : A => π.toAlgHom a 0) ⊆ {0} := by
        rintro _ ⟨a, rfl⟩
        simp
      have hx := closure_mono hsub (hd x)
      have hy := closure_mono hsub (hd y)
      rw [closure_singleton] at hx hy
      exact (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
  · rintro ⟨hA, hH⟩
    refine ⟨0, ⟨fun x => ?_, fun a _ => Subsingleton.elim a 0⟩, fun y _ => Subsingleton.elim y 0⟩
    rw [Subsingleton.elim x (π.toAlgHom 0 0)]
    exact subset_closure ⟨0, rfl⟩
