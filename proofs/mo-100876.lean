import OMAStatements.S_mo_100876
import Mathlib

/-!
The set of s with Q(s) an initial segment of A is infinite, so it contains a string of length
at least n, and by monotonicity of Q its prefix s' of length n is also in the set. The
computation from Q(s') at n converges, with some value y'. Two initial segments of A are
comparable, so by the use principle y = y', and y' is one of the values in the maximum.
-/

theorem OMA.solution : type_of% @OMA.S_mo_100876.main := by
  intro Phi hUse Q hQ _ hConv A hInf _ n y hy
  obtain ⟨s, hsI, hsn⟩ : ∃ s : List Bool, OMA.S_mo_100876.IsInit (Q s) A ∧ n ≤ s.length := by
    by_contra hcon
    refine hInf ((List.finite_length_lt Bool n).subset (fun s hs => ?_))
    by_contra hlt
    exact hcon ⟨s, hs, not_lt.mp hlt⟩
  obtain ⟨s', hI, hlen⟩ : ∃ s' : List Bool,
      OMA.S_mo_100876.IsInit (Q s') A ∧ s'.length = n := by
    refine ⟨s.take n, fun i hi => ?_, ?_⟩
    · exact ((hQ s (s.take n) (List.take_prefix n s)).getElem hi).trans (hsI i _)
    · rw [List.length_take]
      omega
  subst hlen
  obtain ⟨u, hu, hPu⟩ := hy
  obtain ⟨y', hy'⟩ := Option.isSome_iff_exists.mp (hConv s')
  have hcmp : ∀ a b : List Bool, OMA.S_mo_100876.IsInit a A → OMA.S_mo_100876.IsInit b A →
      a.length ≤ b.length → a <+: b := by
    intro a b ha hb hab
    rw [List.prefix_iff_getElem]
    exact ⟨hab, fun i hi => (ha i hi).trans (hb i (lt_of_lt_of_le hi hab)).symm⟩
  have hyy : y = y' := by
    rcases le_total u.length (Q s').length with hl | hl
    · have h1 := hUse u (Q s') s'.length y (hcmp u _ hu hI hl) hPu
      rw [hy'] at h1
      exact (Option.some.inj h1).symm
    · have h1 := hUse (Q s') u s'.length y' (hcmp _ u hI hu hl) hy'
      rw [hPu] at h1
      exact Option.some.inj h1
  subst hyy
  have hv : List.ofFn (fun i : Fin s'.length => s'[i.val]) = s' := List.ofFn_getElem
  have hle := Finset.le_sup
    (f := fun v : Fin s'.length → Bool => (Phi (Q (List.ofFn v)) s'.length).getD 0)
    (Finset.mem_univ (fun i : Fin s'.length => s'[i.val]))
  have he : (Phi (Q (List.ofFn (fun i : Fin s'.length => s'[i.val]))) s'.length).getD 0 = y := by
    rw [hv, hy', Option.getD_some]
  exact le_of_eq_of_le he.symm hle
