import OMAStatements.S_mo_81741
import Mathlib

/-!
Conjugating by a permutation matrix reindexes entries: (P B Pᵀ) i j = B (p i) (p j).
Expanding normSq (a - b) = normSq a + normSq b - 2 Re (a conj b), the loss equals a constant
(the permutation only reindexes the entries of B) minus twice the score, which gives the
equivalence. A minimiser exists since the permutation group is finite.
-/

theorem OMA.solution : type_of% @OMA.S_mo_81741.main := by
  intro n Q B _ _ T
  have hns : ∀ a b : ℂ, Complex.normSq (a - b)
      = Complex.normSq a + Complex.normSq b - 2 * (a * star b).re := fun a b =>
    Complex.normSq_sub a b
  have key : ∀ p : Equiv.Perm (Fin n), OMA.S_mo_81741.loss T B p =
      (∑ i, ∑ j, Complex.normSq (T i j)) + (∑ i, ∑ j, Complex.normSq (B i j))
        - 2 * OMA.S_mo_81741.score T B p := by
    intro p
    have hB : ∑ i, ∑ j, Complex.normSq (B (p i) (p j)) = ∑ i, ∑ j, Complex.normSq (B i j) := by
      calc ∑ i, ∑ j, Complex.normSq (B (p i) (p j)) = ∑ i, ∑ j, Complex.normSq (B (p i) j) :=
            Finset.sum_congr rfl (fun i _ => Equiv.sum_comp p (fun j => Complex.normSq (B (p i) j)))
        _ = ∑ i, ∑ j, Complex.normSq (B i j) :=
            Equiv.sum_comp p (fun i => ∑ j, Complex.normSq (B i j))
    rw [← hB]
    simp only [OMA.S_mo_81741.loss, OMA.S_mo_81741.score, hns, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨?_, ?_, ?_⟩
  · intro p
    unfold OMA.S_mo_81741.loss
    congr 1
    ext i
    congr 1
    ext j
    rw [Matrix.transpose_permMatrix, Equiv.Perm.permMatrix, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
    simp [Equiv.Perm.inv_def]
  · intro p q
    rw [key p, key q]
    constructor <;> intro h <;> linarith
  · obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ
      (fun p => OMA.S_mo_81741.loss T B p) Finset.univ_nonempty
    exact ⟨p, fun q => hp q (Finset.mem_univ q)⟩
