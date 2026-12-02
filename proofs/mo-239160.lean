import OMAStatements.S_mo_239160
import Mathlib

/-!
A family of permutation bit matrices is the same thing as a family of permutations `p`, with
bit `(x, y)` set exactly when `p x = y`; then the decoded square is the image of `M` under the
map `t ↦ (i ↦ p i (t (s i)))`, which is injective. Given a main-class representative, mark the
triples of `M` whose image lies in `L`: they are at least as many as the cells of `U ∩ L`.
Conversely the images of marked triples lie in `U ∩ L`, because a marked triple cannot map to a
nonentry of `L`, and injectivity gives the bound on the number of matching cells.
-/

private lemma mo_239160_perm (b : Fin 9 → Fin 9 → Bool) (h1 : ∀ x, ∃! y, b x y = true)
    (h2 : ∀ y, ∃! x, b x y = true) :
    ∃ p : Equiv.Perm (Fin 9), ∀ x y, p x = y ↔ b x y = true := by
  have hex : ∀ x, ∃ y, b x y = true ∧ ∀ y', b x y' = true → y' = y := fun x => h1 x
  choose f hf huniq using hex
  have hinj : Function.Injective f := by
    intro x x' hxx
    obtain ⟨x0, _, hx0⟩ := h2 (f x)
    have e1 := hx0 x (hf x)
    have e2 := hx0 x' (by rw [hxx]; exact hf x')
    rw [e1, e2]
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj), fun x y => ?_⟩
  constructor
  · intro h
    rw [← h]
    exact hf x
  · intro h
    exact (huniq x y h).symm

open OMA.S_mo_239160 in
theorem OMA.solution : type_of% @OMA.S_mo_239160.main := by
  intro L M _ _ U k
  constructor
  · rintro ⟨⟨s, p, rfl⟩, hk⟩
    refine ⟨s, fun i x y => decide (p i x = y),
      M.filter (fun t => (fun i => p i (t (s i))) ∈ L),
      ⟨⟨?_, ?_⟩, Finset.filter_subset _ _, ?_, ?_⟩, ?_⟩
    · intro i x
      exact ⟨p i x, decide_eq_true rfl, fun y hy => (of_decide_eq_true hy).symm⟩
    · intro i y
      refine ⟨(p i).symm y, decide_eq_true ((p i).apply_symm_apply y), fun x hx => ?_⟩
      have hxy : p i x = y := of_decide_eq_true hx
      rw [← hxy, Equiv.symm_apply_apply]
    · have hsub : (M.image (fun t i => p i (t (s i))) ∩ L) ⊆
          (M.filter (fun t => (fun i => p i (t (s i))) ∈ L)).image
            (fun t i => p i (t (s i))) := by
        intro u hu
        rw [Finset.mem_inter, Finset.mem_image] at hu
        obtain ⟨⟨t, ht, rfl⟩, huL⟩ := hu
        exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨ht, huL⟩, rfl⟩
      exact hk.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
    · intro t ht u hu
      by_contra hcon
      apply hu
      have hall : ∀ i, p i (t (s i)) = u i := by
        intro i
        by_contra hi
        exact hcon ⟨i, decide_eq_false hi⟩
      have hfun : (fun i => p i (t (s i))) = u := funext hall
      rw [← hfun]
      exact (Finset.mem_filter.mp ht).2
    · ext u
      simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        decide_eq_true_eq]
      constructor
      · rintro ⟨t, ht, h⟩
        exact ⟨t, ht, funext h⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, fun i => rfl⟩
  · rintro ⟨s, b, marked, ⟨⟨hb1, hb2⟩, hsub, hk, hmark⟩, rfl⟩
    have hp : ∀ i, ∃ p : Equiv.Perm V, ∀ x y, p x = y ↔ b i x y = true :=
      fun i => mo_239160_perm (b i) (hb1 i) (hb2 i)
    choose p hp using hp
    have hdec : decode M s b = M.image (fun t i => p i (t (s i))) := by
      ext u
      simp only [decode, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨t, ht, h⟩
        exact ⟨t, ht, funext fun i => (hp i _ _).mpr (h i)⟩
      · rintro ⟨t, ht, rfl⟩
        exact ⟨t, ht, fun i => (hp i _ _).mp rfl⟩
    refine ⟨⟨s, p, hdec⟩, ?_⟩
    have hinj : Function.Injective (fun (t : T) (i : Ax) => p i (t (s i))) := by
      intro t t' h
      funext j
      have hj := congrFun h (s.symm j)
      simp only [Equiv.apply_symm_apply] at hj
      exact (p (s.symm j)).injective hj
    have hsub2 : marked.image (fun t i => p i (t (s i))) ⊆ decode M s b ∩ L := by
      intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
      rw [Finset.mem_inter, hdec]
      refine ⟨Finset.mem_image.mpr ⟨t, hsub ht, rfl⟩, ?_⟩
      by_contra hnL
      obtain ⟨i, hi⟩ := hmark t ht _ hnL
      have htrue : b i (t (s i)) (p i (t (s i))) = true := (hp i _ _).mp rfl
      exact Bool.false_ne_true (hi.symm.trans htrue)
    calc k ≤ marked.card := hk
      _ = (marked.image (fun t i => p i (t (s i)))).card :=
        (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (decode M s b ∩ L).card := Finset.card_le_card hsub2
