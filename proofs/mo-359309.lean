import OMAStatements.S_mo_359309
import Mathlib

/-!
Count fibres of `x ↦ x ^ 2`: the fibre of `0` is `{0}` and the fibre of a nonzero square
`y ^ 2` is `{y, -y}` (two elements since the characteristic is not `2`). Hence
`q = 1 + 2 m` with `m` the number of nonzero squares. The squares of `ℙ¹(F) = Option F`
are `insertNone` of the squares of `F`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_359309.main := by
  intro F _ _ _ hodd
  dsimp only
  obtain ⟨S, hS⟩ : ∃ S, S = Finset.univ.image (fun x : F => x ^ 2) := ⟨_, rfl⟩
  rw [← hS]
  have hF : ringChar F ≠ 2 := by
    intro h
    have := FiniteField.even_card_of_char_two h
    rw [Nat.odd_iff] at hodd
    omega
  have h0 : (0 : F) ∈ S := by
    rw [hS]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  have hfib0 : (Finset.univ.filter (fun x : F => x ^ 2 = 0)).card = 1 := by
    rw [Finset.card_eq_one]
    exact ⟨0, by ext x; simp⟩
  have hfib : ∀ s ∈ S.erase 0, (Finset.univ.filter (fun x : F => x ^ 2 = s)).card = 2 := by
    intro s hs
    obtain ⟨hs0, hsS⟩ := Finset.mem_erase.mp hs
    rw [hS] at hsS
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hsS
    have hy : y ≠ 0 := by
      rintro rfl
      apply hs0
      simp
    have hny : y ≠ -y := by
      intro h
      have h2 : (2 : F) * y = 0 := by linear_combination h
      rcases mul_eq_zero.mp h2 with h3 | h3
      · exact Ring.two_ne_zero hF h3
      · exact hy h3
    have hset : Finset.univ.filter (fun x : F => x ^ 2 = y ^ 2) = {y, -y} := by
      ext x
      rw [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => sq_eq_sq_iff_eq_or_eq_neg.mp h.2,
        fun h => ⟨Finset.mem_univ _, sq_eq_sq_iff_eq_or_eq_neg.mpr h⟩⟩
    exact (congrArg Finset.card hset).trans (Finset.card_pair hny)
  have hcard : Fintype.card F = 1 + 2 * (S.erase 0).card := by
    have e := Finset.card_eq_sum_card_image (fun x : F => x ^ 2) Finset.univ
    rw [Finset.card_univ, ← hS, ← Finset.add_sum_erase S _ h0] at e
    have e2 : ∑ b ∈ S.erase 0, (Finset.univ.filter (fun x : F => x ^ 2 = b)).card =
        ∑ b ∈ S.erase 0, 2 := Finset.sum_congr rfl hfib
    rw [Finset.sum_const, smul_eq_mul] at e2
    linarith
  have hSc : S.card = (S.erase 0).card + 1 := (Finset.card_erase_add_one h0).symm
  have hP : Finset.univ.image (Option.map (fun x : F => x ^ 2)) = Finset.insertNone S := by
    ext o
    rcases o with _ | b
    · exact iff_of_true (Finset.mem_image.mpr ⟨none, Finset.mem_univ _, rfl⟩)
        Finset.none_mem_insertNone
    · rw [Finset.some_mem_insertNone, hS, Finset.mem_image, Finset.mem_image]
      constructor
      · rintro ⟨a, -, ha⟩
        rcases a with _ | x
        · cases ha
        · exact ⟨x, Finset.mem_univ _, Option.some.inj ha⟩
      · rintro ⟨x, -, hx⟩
        exact ⟨some x, Finset.mem_univ _, congrArg some hx⟩
  refine ⟨by omega, by omega, ?_⟩
  rw [hP, Finset.card_insertNone]
  omega
