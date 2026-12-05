import OMAStatements.S_mo_207694
import Mathlib

/-!
Back-and-forth for dense linear orders without endpoints. A one-point extension of a finite
diagram is found with `Order.exists_between_finsets`; truth of infinitary formulas is then
preserved by induction on the formula; finally the definable set is a union of points `a i` and
open intervals between consecutive parameters, since all points of such an interval have the same
diagram over the parameters.
-/

open OMA.S_mo_207694 in
theorem OMA.solution : type_of% @OMA.S_mo_207694.main := by
  have snocD : ∀ {A B : Type} [LinearOrder A] [LinearOrder B] {n : ℕ} (a : Fin n → A)
      (b : Fin n → B) (x : A) (y : B), Diagram a b → (∀ i, a i < x ↔ b i < y) →
      (∀ i, x < a i ↔ y < b i) → Diagram (Fin.snoc a x) (Fin.snoc b y) := by
    intro A B _ _ n a b x y hd h1 h2 i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact h2 j
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact h1 i
      | cast j =>
        simp only [Fin.snoc_castSucc]
        exact hd i j
  have ext1 : ∀ {A B : Type} [LinearOrder A] [LinearOrder B] [DenselyOrdered B] [NoMinOrder B]
      [NoMaxOrder B] [Nonempty B] {n : ℕ} (a : Fin n → A) (b : Fin n → B), Diagram a b →
      ∀ x, ∃ y, Diagram (Fin.snoc a x) (Fin.snoc b y) := by
    intro A B _ _ _ _ _ _ n a b hd x
    by_cases hx : ∃ i, a i = x
    · obtain ⟨i₀, rfl⟩ := hx
      exact ⟨b i₀, snocD a b _ _ hd (fun i => hd i i₀) (fun i => hd i₀ i)⟩
    · have hne : ∀ i, a i ≠ x := fun i h => hx ⟨i, h⟩
      obtain ⟨y, hy1, hy2⟩ := Order.exists_between_finsets
        ((Finset.univ.filter fun i => a i < x).image b)
        ((Finset.univ.filter fun i => x < a i).image b) (by
          intro p hp q hq
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
          obtain ⟨i, hi, rfl⟩ := hp
          obtain ⟨j, hj, rfl⟩ := hq
          exact (hd i j).1 (hi.trans hj))
      refine ⟨y, snocD a b x y hd
        (fun i => ⟨fun h => hy1 _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)), fun h => ?_⟩)
        (fun i => ⟨fun h => hy2 _ (Finset.mem_image_of_mem _
          (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)), fun h => ?_⟩)⟩
      · rcases lt_or_gt_of_ne (hne i) with h' | h'
        · exact h'
        · exact absurd (hy2 _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩))) (lt_asymm h)
      · rcases lt_or_gt_of_ne (hne i) with h' | h'
        · exact absurd (hy1 _ (Finset.mem_image_of_mem _
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, h'⟩))) (lt_asymm h)
        · exact h'
  have truth : ∀ {A B : Type} [LinearOrder A] [LinearOrder B] [DenselyOrdered A]
      [DenselyOrdered B] [NoMinOrder A] [NoMaxOrder A] [NoMinOrder B] [NoMaxOrder B] [Nonempty A]
      [Nonempty B] {n : ℕ} (f : Form n) (a : Fin n → A) (b : Fin n → B), Diagram a b →
      (Holds f a ↔ Holds f b) := by
    intro A B _ _ _ _ _ _ _ _ _ _ n f
    induction f with
    | lt i j =>
      intro a b hd
      exact hd i j
    | neg f ih =>
      intro a b hd
      exact not_congr (ih a b hd)
    | allOf f ih =>
      intro a b hd
      exact forall_congr' fun k => ih k a b hd
    | ex f ih =>
      intro a b hd
      constructor
      · rintro ⟨x, hx⟩
        obtain ⟨y, hy⟩ := ext1 a b hd x
        exact ⟨y, (ih _ _ hy).mp hx⟩
      · rintro ⟨y, hy⟩
        obtain ⟨x, hx⟩ := ext1 b a (fun i j => (hd i j).symm) y
        exact ⟨x, (ih _ _ fun i j => (hx i j).symm).mpr hy⟩
  refine ⟨fun a b hd x => ext1 a b hd x, fun f a b hd => truth f a b hd, ?_⟩
  intro A _ _ _ _ _ n f a
  classical
  let D : Set A := {x | Holds f (Fin.snoc a x)}
  have hom : ∀ x x', (∀ i, a i < x ↔ a i < x') → (∀ i, x < a i ↔ x' < a i) →
      (x ∈ D ↔ x' ∈ D) := fun x x' h1 h2 =>
    truth f _ _ (snocD a a x x' (fun _ _ => Iff.rfl) h1 h2)
  let I : Option A → Option A → Set A := fun l r => {x | (∀ c ∈ l, c < x) ∧ (∀ c ∈ r, x < c)}
  let O : Finset (Option A) := insert none (Finset.univ.image fun i => some (a i))
  let cand : Finset (Set A) :=
    (Finset.univ.image fun i => ({a i} : Set A)) ∪ ((O ×ˢ O).image fun p => I p.1 p.2)
  refine ⟨cand.filter fun s => s ⊆ D, ?_, ?_⟩
  · intro s hs
    rcases Finset.mem_union.1 (Finset.mem_filter.1 hs).1 with h | h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
      exact Or.inl ⟨a i, rfl⟩
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 h
      exact Or.inr ⟨p.1, p.2, rfl⟩
  · ext x
    rw [Set.mem_iUnion₂]
    constructor
    · intro hx
      by_cases hxa : ∃ i, a i = x
      · obtain ⟨i, rfl⟩ := hxa
        refine ⟨{a i}, Finset.mem_filter.2 ⟨Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ i)), ?_⟩, rfl⟩
        intro y hy
        rw [Set.mem_singleton_iff.1 hy]
        exact hx
      · have hne : ∀ i, a i ≠ x := fun i h => hxa ⟨i, h⟩
        have hl : ∃ l ∈ O, (∀ c ∈ l, c < x) ∧
            ∀ x', (∀ c ∈ l, c < x') → ∀ i, a i < x → a i < x' := by
          by_cases hlo : (Finset.univ.filter fun i => a i < x).Nonempty
          · obtain ⟨i₁, hi₁, hmax⟩ := Finset.exists_max_image _ a hlo
            have hi₁' : a i₁ < x := (Finset.mem_filter.1 hi₁).2
            refine ⟨some (a i₁), Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_, ?_⟩
            · intro c hc
              rw [← Option.some_inj.1 (Option.mem_def.1 hc)]
              exact hi₁'
            · intro x' hx' i hi
              exact lt_of_le_of_lt (hmax i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
                (hx' _ rfl)
          · refine ⟨none, Finset.mem_insert_self _ _, fun c hc => by simp at hc,
              fun x' _ i hi => (hlo ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩).elim⟩
        have hr : ∃ r ∈ O, (∀ c ∈ r, x < c) ∧
            ∀ x', (∀ c ∈ r, x' < c) → ∀ i, x < a i → x' < a i := by
          by_cases hhi : (Finset.univ.filter fun i => x < a i).Nonempty
          · obtain ⟨i₂, hi₂, hmin⟩ := Finset.exists_min_image _ a hhi
            have hi₂' : x < a i₂ := (Finset.mem_filter.1 hi₂).2
            refine ⟨some (a i₂), Finset.mem_insert_of_mem
              (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_, ?_⟩
            · intro c hc
              rw [← Option.some_inj.1 (Option.mem_def.1 hc)]
              exact hi₂'
            · intro x' hx' i hi
              exact lt_of_lt_of_le (hx' _ rfl)
                (hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩))
          · refine ⟨none, Finset.mem_insert_self _ _, fun c hc => by simp at hc,
              fun x' _ i hi => (hhi ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩).elim⟩
        obtain ⟨l, hlO, hlx, hl'⟩ := hl
        obtain ⟨r, hrO, hrx, hr'⟩ := hr
        refine ⟨I l r, Finset.mem_filter.2 ⟨Finset.mem_union_right _
          (Finset.mem_image.2 ⟨(l, r), Finset.mem_product.2 ⟨hlO, hrO⟩, rfl⟩), ?_⟩,
          hlx, hrx⟩
        intro x' hx'
        obtain ⟨h1, h2⟩ := hx'
        refine (hom x x' (fun i => ⟨hl' x' h1 i, fun h => ?_⟩)
          (fun i => ⟨hr' x' h2 i, fun h => ?_⟩)).1 hx
        · rcases lt_or_gt_of_ne (hne i) with h' | h'
          · exact h'
          · exact absurd (hr' x' h2 i h') (lt_asymm h)
        · rcases lt_or_gt_of_ne (hne i) with h' | h'
          · exact absurd (hl' x' h1 i h') (lt_asymm h)
          · exact h'
    · rintro ⟨s, hs, hxs⟩
      exact (Finset.mem_filter.1 hs).2 hxs
