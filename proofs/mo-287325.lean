import OMAStatements.S_mo_287325
import Mathlib

/-!
If a formula has a non-model `x₀`, some clause is falsified by `x₀`. That clause mentions at most
three of the `n > 3` variables, so flipping `x₀` at an unmentioned variable gives a second non-model.
Hence the number of models is never `2 ^ n - 1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_287325.main := by
  intro n hn
  rw [OMA.S_mo_287325.outputs, Finset.filter_eq_empty_iff]
  intro f _ hf
  have hcard : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ ∉ OMA.S_mo_287325.models f := by
    by_contra hne
    rw [not_exists] at hne
    have hu : OMA.S_mo_287325.models f = Finset.univ :=
      Finset.eq_univ_iff_forall.mpr fun x => not_not.mp (hne x)
    rw [hu, Finset.card_univ, hcard] at hf
    omega
  obtain ⟨c, hcf, hc⟩ : ∃ c ∈ f, ∀ l ∈ c.val, x₀ l.1 ≠ l.2 := by
    by_contra hc
    apply hx₀
    rw [OMA.S_mo_287325.models, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun c hcf => ?_⟩
    by_contra hl
    exact hc ⟨c, hcf, fun l hl' heq => hl ⟨l, hl', heq⟩⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin n, v ∉ c.val.image Prod.fst := by
    by_contra hv
    rw [not_exists] at hv
    have hsub : (Finset.univ : Finset (Fin n)) ⊆ c.val.image Prod.fst :=
      fun w _ => not_not.mp (hv w)
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_image_le (s := c.val) (f := Prod.fst)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h3 := c.property
    omega
  obtain ⟨x₁, hx₁v, hx₁o⟩ : ∃ x₁ : Fin n → Bool, x₁ v = !x₀ v ∧ ∀ w, w ≠ v → x₁ w = x₀ w :=
    ⟨Function.update x₀ v (!x₀ v), Function.update_self _ _ _,
      fun w hw => Function.update_of_ne hw _ _⟩
  have hne : x₀ ≠ x₁ := by
    intro h
    rw [← h] at hx₁v
    exact absurd hx₁v (by cases x₀ v <;> decide)
  have hx₁ : x₁ ∉ OMA.S_mo_287325.models f := by
    intro hm
    rw [OMA.S_mo_287325.models, Finset.mem_filter] at hm
    obtain ⟨l, hl, heq⟩ := hm.2 c hcf
    have hlv : l.1 ≠ v := by
      intro h
      apply hv
      rw [← h]
      exact Finset.mem_image_of_mem Prod.fst hl
    rw [hx₁o _ hlv] at heq
    exact hc l hl heq
  have hc2 : 1 < (Finset.univ \ OMA.S_mo_287325.models f).card :=
    Finset.one_lt_card.mpr ⟨x₀, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx₀⟩,
      x₁, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx₁⟩, hne⟩
  have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (OMA.S_mo_287325.models f))
  rw [Finset.card_univ, hcard] at hsum
  omega
