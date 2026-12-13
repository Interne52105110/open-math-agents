import OMAStatements.S_mo_403668
import Mathlib

/-!
Rank each coordinate by counting the smaller ones. These ranks give
a permutation, and all comparisons persist on an open neighborhood.
-/

open OMA.S_mo_403668 in
theorem OMA.solution : type_of% @OMA.S_mo_403668.main := by
  intro n _
  let S (x : Config n) (i : Fin n) := Finset.univ.filter fun j => x.val j < x.val i
  have mem (x : Config n) (i j : Fin n) : j ∈ S x i ↔ x.val j < x.val i := by
    simp [S]
  let r (x : Config n) (i : Fin n) : Fin n := ⟨(S x i).card, by
    have h : S x i ⊂ Finset.univ := by
      refine ⟨Finset.subset_univ _, fun hs => ?_⟩
      exact lt_irrefl _ ((mem x i i).mp (hs (Finset.mem_univ _)))
    simpa using Finset.card_lt_card h⟩
  have lt (x : Config n) (i j : Fin n) (h : x.val i < x.val j) : r x i < r x j := by
    change (S x i).card < (S x j).card
    apply Finset.card_lt_card
    refine ⟨fun k hk => (mem x j k).mpr (((mem x i k).mp hk).trans h), fun hs => ?_⟩
    exact lt_irrefl _ ((mem x i i).mp (hs ((mem x j i).mpr h)))
  have inj (x : Config n) : Function.Injective (r x) := by
    intro i j h
    rcases lt_trichotomy (x.val i) (x.val j) with e | e | e
    · exact ((lt x i j e).ne h).elim
    · exact x.property e
    · exact ((lt x j i e).ne h.symm).elim
  let M : Matrix (Fin n) (Fin n) ℂ := 1
  refine ⟨fun x => M.submatrix id (r x), ?_, ?_, ?_⟩
  · intro x
    let σ := Equiv.ofBijective (r x) (Finite.injective_iff_bijective.mp (inj x))
    change IsUnit (M.submatrix id σ).det
    rw [Matrix.det_permute', show M = 1 from rfl, Matrix.det_one, mul_one]
    exact (Equiv.Perm.sign σ).isUnit.map (Int.castRingHom ℂ)
  · intro σ x
    let y : Config n := ⟨fun i => x.val (σ⁻¹ i), x.property.comp σ⁻¹.injective⟩
    have h (j : Fin n) : r y j = r x (σ⁻¹ j) := by
      apply Fin.ext
      exact Finset.card_equiv σ⁻¹ fun i => (mem y j i).trans (mem x _ _).symm
    funext i j
    exact congrArg (M i) (h j)
  · intro x
    let U := ⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : x.val i < x.val j),
      {y : Config n | y.val i < y.val j}
    refine ⟨U, ?_, ?_, ?_⟩
    · have c (i : Fin n) : Continuous (fun y : Config n => y.val i) :=
        (continuous_apply i).comp continuous_subtype_val
      exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ => isOpen_lt (c i) (c j)
    · simp [U]
    · intro y hy
      simp only [U, Set.mem_iInter, Set.mem_ofPred_eq] at hy
      have h : r y = r x := by
        funext i
        apply Fin.ext
        change (S y i).card = (S x i).card
        congr 1
        ext j
        rw [mem, mem]
        refine ⟨fun hj => ?_, hy j i⟩
        rcases lt_trichotomy (x.val j) (x.val i) with e | e | e
        · exact e
        · exact (hj.ne (congrArg y.val (x.property e))).elim
        · exact (hj.not_ge (hy i j e).le).elim
      exact congrArg (M.submatrix id) h
