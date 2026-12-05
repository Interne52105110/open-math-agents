import OMAStatements.S_mo_349780
import Mathlib

/-!
By the fiber hypothesis the image is the set of `y` for which the linear system `A(y) x = b(y)`
has a solution. We show by induction on the number of equations that such a solvability locus is
constructible: either the first row vanishes at `y` (then `b₀(y) = 0` and the other rows must be
solvable), or some coefficient `A₀ⱼ(y)` is nonzero, and then solvability is equivalent to that of
the system obtained by the division-free elimination `A₀ⱼ · rowᵢ - Aᵢⱼ · row₀`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_349780.main := by
  intro n m F E k A b hfib
  have hC : ∀ s t : Set (OMA.S_mo_349780.Aff m), s = t → OMA.S_mo_349780.Constructible m s →
      OMA.S_mo_349780.Constructible m t := fun s t h hs => h ▸ hs
  have hUniv : OMA.S_mo_349780.Constructible m Set.univ :=
    hC _ _ (by ext y; simp) (OMA.S_mo_349780.Constructible.zero 0)
  have hNe : ∀ p : MvPolynomial (Fin m) ℝ,
      OMA.S_mo_349780.Constructible m {y | MvPolynomial.eval y p ≠ 0} :=
    fun p => hC _ _ (by ext y; simp) (OMA.S_mo_349780.Constructible.zero p).compl
  have hUnion : ∀ (N : ℕ) (P : Fin N → Set (OMA.S_mo_349780.Aff m)),
      (∀ j, OMA.S_mo_349780.Constructible m (P j)) →
      OMA.S_mo_349780.Constructible m {y | ∃ j, y ∈ P j} := by
    intro N
    induction N with
    | zero =>
      intro P _
      exact hC _ _ (by ext y; simp) hUniv.compl
    | succ N ih =>
      intro P hP
      exact hC _ _ (by ext y; simp [Fin.exists_fin_succ])
        ((hP 0).union (ih (fun j => P j.succ) (fun j => hP j.succ)))
  have hexp : ∀ (p q : ℝ) (c d x : Fin n → ℝ),
      ∑ l, (p * c l - q * d l) * x l = p * ∑ l, c l * x l - q * ∑ l, d l * x l := by
    intro p q c d x
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun l _ => by ring)
  have hSolv : ∀ (K : ℕ) (A' : Fin K → Fin n → MvPolynomial (Fin m) ℝ)
      (b' : Fin K → MvPolynomial (Fin m) ℝ),
      OMA.S_mo_349780.Constructible m {y | ∃ x : Fin n → ℝ,
        ∀ i, ∑ j, MvPolynomial.eval y (A' i j) * x j = MvPolynomial.eval y (b' i)} := by
    intro K
    induction K with
    | zero =>
      intro A' b'
      exact hC _ _ (by ext y; simp) hUniv
    | succ K ih =>
      intro A' b'
      have hZ := ((hUnion n (fun j => {y | MvPolynomial.eval y (A' 0 j) ≠ 0})
        (fun j => hNe _)).compl.inter (OMA.S_mo_349780.Constructible.zero (b' 0))).inter
        (ih (fun i => A' i.succ) (fun i => b' i.succ))
      have hN := hUnion n (fun j => {y | MvPolynomial.eval y (A' 0 j) ≠ 0} ∩
        {y | ∃ x : Fin n → ℝ, ∀ i : Fin K,
          ∑ l, MvPolynomial.eval y (A' 0 j * A' i.succ l - A' i.succ j * A' 0 l) * x l =
            MvPolynomial.eval y (A' 0 j * b' i.succ - A' i.succ j * b' 0)})
        (fun j => (hNe _).inter (ih (fun i l => A' 0 j * A' i.succ l - A' i.succ j * A' 0 l)
          (fun i => A' 0 j * b' i.succ - A' i.succ j * b' 0)))
      refine hC _ _ ?_ (hZ.union hN)
      ext y
      constructor
      · rintro (⟨⟨h0, hb⟩, x, hx⟩ | ⟨j, hj, x, hx⟩)
        · have hz : ∀ l, MvPolynomial.eval y (A' 0 l) = 0 :=
            fun l => by_contra (fun h => h0 ⟨l, h⟩)
          refine ⟨x, fun i => ?_⟩
          induction i using Fin.cases with
          | zero =>
            rw [show MvPolynomial.eval y (b' 0) = 0 from hb]
            exact Finset.sum_eq_zero (fun l _ => by rw [hz l, zero_mul])
          | succ i => exact hx i
        · have hj' : MvPolynomial.eval y (A' 0 j) ≠ 0 := hj
          let t : ℝ := (MvPolynomial.eval y (b' 0) -
            ∑ l, MvPolynomial.eval y (A' 0 l) * x l) / MvPolynomial.eval y (A' 0 j)
          have ht : MvPolynomial.eval y (A' 0 j) * t =
              MvPolynomial.eval y (b' 0) - ∑ l, MvPolynomial.eval y (A' 0 l) * x l :=
            mul_div_cancel₀ _ hj'
          let x' : Fin n → ℝ := fun l => x l + if l = j then t else 0
          have hsum : ∀ c : Fin n → ℝ, ∑ l, c l * x' l = ∑ l, c l * x l + c j * t := by
            intro c
            simp [x', mul_add, Finset.sum_add_distrib]
          refine ⟨x', fun i => ?_⟩
          induction i using Fin.cases with
          | zero =>
            rw [hsum]
            linarith
          | succ i =>
            rw [hsum]
            have hx' := hx i
            simp only [map_sub, map_mul] at hx'
            rw [hexp] at hx'
            apply mul_left_cancel₀ hj'
            linear_combination hx' + MvPolynomial.eval y (A' i.succ j) * ht
      · rintro ⟨x, hx⟩
        by_cases h : ∃ j, MvPolynomial.eval y (A' 0 j) ≠ 0
        · obtain ⟨j, hj⟩ := h
          refine Or.inr ⟨j, hj, x, fun i => ?_⟩
          simp only [map_sub, map_mul]
          exact (hexp _ _ (fun l => MvPolynomial.eval y (A' i.succ l))
            (fun l => MvPolynomial.eval y (A' 0 l)) x).trans (by rw [hx i.succ, hx 0])
        · have hz : ∀ l, MvPolynomial.eval y (A' 0 l) = 0 :=
            fun l => by_contra (fun h' => h ⟨l, h'⟩)
          refine Or.inl ⟨⟨h, ?_⟩, x, fun i => hx i.succ⟩
          show MvPolynomial.eval y (b' 0) = 0
          rw [← hx 0]
          exact Finset.sum_eq_zero (fun l _ => by rw [hz l, zero_mul])
  refine hC _ _ ?_ (hSolv k A b)
  ext y
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hE, hF⟩ := (hfib y x).2 hx
    exact ⟨x, hE, funext hF⟩
  · rintro ⟨x, hE, rfl⟩
    exact ⟨x, (hfib _ x).1 ⟨hE, fun j => rfl⟩⟩
