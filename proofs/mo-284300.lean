import OMAStatements.S_mo_284300
import Mathlib

/-!
Double counting. Summing the multiplicity over the nonzero vectors counts, for each hyperplane,
its 2^n - 1 nonzero vectors, so the total is d (2^n - 1). The vectors of multiplicity at least m
are counted by the sum of the t H k for k between m and d, and each contributes at least m.
-/

theorem OMA.solution : type_of% @OMA.S_mo_284300.main := by
  classical
  intro n d m _ _ _ H _ hH
  set N := (Finset.univ : Finset (OMA.S_mo_284300.V n)).erase 0 with hNdef
  have hmle : ∀ x, OMA.S_mo_284300.mult H x ≤ d := by
    intro x
    unfold OMA.S_mo_284300.mult
    exact (Finset.card_le_univ _).trans (by simp)
  have hcardH : ∀ i, ((Finset.univ : Finset (OMA.S_mo_284300.V n)).filter
      (fun x => x ∈ H i)).card = 2 ^ n := by
    intro i
    calc ((Finset.univ : Finset (OMA.S_mo_284300.V n)).filter (fun x => x ∈ H i)).card
        = Fintype.card (H i) := by
          convert (Fintype.card_subtype (fun x => x ∈ H i)).symm
      _ = 2 ^ n := by
          rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := H i), ZMod.card, hH i]
  have hNi : ∀ i, (N.filter (fun x => x ∈ H i)).card = 2 ^ n - 1 := by
    intro i
    rw [hNdef, Finset.filter_erase, Finset.card_erase_of_mem
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, (H i).zero_mem⟩), hcardH i]
  have hm : ∀ x, OMA.S_mo_284300.mult H x = ∑ i, if x ∈ H i then 1 else 0 := by
    intro x
    exact Finset.card_filter _ _
  have hsumd : ∑ x ∈ N, OMA.S_mo_284300.mult H x = d * (2 ^ n - 1) := by
    rw [Finset.sum_congr rfl (fun x _ => hm x), Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun i _ => by rw [← Finset.card_filter])]
    simp only [hNi]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hfib : ∑ k ∈ Finset.Icc m d, OMA.S_mo_284300.t H k
      = (N.filter (fun x => m ≤ OMA.S_mo_284300.mult H x)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := OMA.S_mo_284300.mult H) (t := Finset.Icc m d)
      (fun x hx => by
        rw [Finset.mem_coe, Finset.mem_filter] at hx
        rw [Finset.mem_coe, Finset.mem_Icc]
        exact ⟨hx.2, hmle x⟩)]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    have e : (N.filter (fun x => m ≤ OMA.S_mo_284300.mult H x)).filter
        (fun x => OMA.S_mo_284300.mult H x = k) = N.filter (fun x => OMA.S_mo_284300.mult H x = k) := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨a, _⟩, c⟩
        exact ⟨a, c⟩
      · rintro ⟨a, c⟩
        exact ⟨⟨a, by omega⟩, c⟩
    rw [e]
    rfl
  rw [hfib]
  calc m * (N.filter (fun x => m ≤ OMA.S_mo_284300.mult H x)).card
      = (N.filter (fun x => m ≤ OMA.S_mo_284300.mult H x)).card • m := by
        rw [smul_eq_mul, mul_comm]
    _ ≤ ∑ x ∈ N.filter (fun x => m ≤ OMA.S_mo_284300.mult H x), OMA.S_mo_284300.mult H x :=
        Finset.card_nsmul_le_sum _ _ _ (fun x hx => (Finset.mem_filter.1 hx).2)
    _ ≤ ∑ x ∈ N, OMA.S_mo_284300.mult H x :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = d * (2 ^ n - 1) := hsumd
