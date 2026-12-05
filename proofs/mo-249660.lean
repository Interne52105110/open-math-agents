import OMAStatements.S_mo_249660
import Mathlib

/-!
Part 1: under separation every edge label lies in `Icc 1 m`, so injectivity of the edge labels
is equivalent (by counting, `m` edges) to the image being all of `Icc 1 m`.
Part 2: unfold the exhaustive search; an injective self-map of the finite host is a permutation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_249660.main := by
  have h1 : ∀ {n m : ℕ} (E : OMA.S_mo_249660.Edges n m) (f : OMA.S_mo_249660.Label n m)
      (k : Fin (m+1)), OMA.S_mo_249660.alpha E f k ↔ Function.Injective f ∧
        OMA.S_mo_249660.separated E f k ∧
        Finset.univ.image (OMA.S_mo_249660.diff E f) = Finset.Icc 1 m := by
    intro n m E f k
    have hrange : OMA.S_mo_249660.separated E f k →
        ∀ i, OMA.S_mo_249660.diff E f i ∈ Finset.Icc 1 m := by
      intro hs i
      obtain ⟨ha, hb⟩ : min (f (E i).1) (f (E i).2) ≤ k ∧ k < max (f (E i).1) (f (E i).2) := hs i
      have hne : f (E i).1 ≠ f (E i).2 := by
        intro h
        rw [h, min_self] at ha
        rw [h, max_self] at hb
        exact lt_irrefl _ (lt_of_le_of_lt ha hb)
      have hne' : (f (E i).1).val ≠ (f (E i).2).val := Fin.val_ne_of_ne hne
      have hx := (f (E i).1).is_lt
      have hy := (f (E i).2).is_lt
      rw [Finset.mem_Icc]
      unfold OMA.S_mo_249660.diff Nat.dist
      omega
    unfold OMA.S_mo_249660.alpha
    constructor
    · rintro ⟨hf, hs, hd⟩
      refine ⟨hf, hs, ?_⟩
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨i, _, rfl⟩ := hx
        exact hrange hs i
      · rw [Nat.card_Icc, Finset.card_image_of_injective _ hd, Finset.card_univ, Fintype.card_fin]
        omega
    · rintro ⟨hf, hs, hd⟩
      refine ⟨hf, hs, ?_⟩
      have hc : (Finset.univ.image (OMA.S_mo_249660.diff E f)).card =
          (Finset.univ : Finset (Fin m)).card := by
        rw [hd, Nat.card_Icc, Finset.card_univ, Fintype.card_fin]
        omega
      have hinj := Finset.card_image_iff.mp hc
      intro a b hab
      exact hinj (Finset.mem_coe.mpr (Finset.mem_univ a)) (Finset.mem_coe.mpr (Finset.mem_univ b)) hab
  refine ⟨h1, ?_⟩
  intro n m _ E D
  have hsearch : ∀ {A : Type} [Fintype A] (q : A → Bool),
      OMA.S_mo_249660.search q = true ↔ ∃ a, q a = true := by
    intro A _ q
    unfold OMA.S_mo_249660.search
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨a, (Finset.mem_filter.mp ha).2⟩
    · rintro ⟨a, ha⟩
      exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  simp only [OMA.S_mo_249660.test, hsearch, decide_eq_true_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨f, k, ⟨⟨hf, hs⟩, hd⟩, p, hp, himg⟩
    refine ⟨f, k, Equiv.ofBijective p (Finite.injective_iff_bijective.mp hp),
      (h1 E f k).mpr ⟨hf, hs, hd⟩, ?_⟩
    intro B
    rw [← himg]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact Iff.rfl
  · rintro ⟨f, k, p, halpha, hD⟩
    obtain ⟨hf, hs, hd⟩ := (h1 E f k).mp halpha
    refine ⟨f, k, ⟨⟨hf, hs⟩, hd⟩, p, p.injective, ?_⟩
    ext B
    rw [hD B]
    simp
