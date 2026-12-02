import OMAStatements.S_arxiv_2509_00227
import Mathlib

/-!
Let T be the sum of all entries of G. For a factorization G = A * B without isolated vertices,
every column l of A and row l of B carry positive entries, so each l contributes at least 1 to T,
hence q ≤ T; and every entry of A or B is bounded by an entry of G, hence by T. So the set lies in
a finite union over q ≤ T of products of finite sets of matrices with entries at most T.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_00227.main := by
  intro m n G
  obtain ⟨T, hT⟩ : ∃ T, T = ∑ i, ∑ j, G i j := ⟨_, rfl⟩
  have hGle : ∀ i j, G i j ≤ T := by
    intro i j
    rw [hT]
    exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j', G i j') (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i))
  have hfin : ∀ a b : ℕ, Set.Finite {M : Matrix (Fin a) (Fin b) ℕ | ∀ i l, M i l ≤ T} := by
    intro a b
    have h : {M : Matrix (Fin a) (Fin b) ℕ | ∀ i l, M i l ≤ T} =
        Set.pi Set.univ (fun _ => Set.pi Set.univ (fun _ => Set.Iic T)) := by
      ext M
      exact ⟨fun h i _ l _ => h i l, fun h i l => h i trivial l trivial⟩
    rw [h]
    exact Set.Finite.pi (fun _ => Set.Finite.pi (fun _ => Set.finite_Iic T))
  apply Set.Finite.subset ((Set.finite_Iic T).biUnion
    (fun q _ => ((hfin m q).prod (hfin q n)).image (Sigma.mk q)))
  rintro ⟨q, A, B⟩ ⟨hAB, ⟨-, hAc⟩, ⟨hBr, -⟩⟩
  have hG : ∀ i j, G i j = ∑ l, A i l * B l j := by
    intro i j
    rw [← hAB]
    exact Matrix.mul_apply
  choose ic hic using hAc
  choose jr hjr using hBr
  have hq : q ≤ T := by
    calc q = ∑ _l : Fin q, 1 := by simp
      _ ≤ ∑ l, A (ic l) l * B l (jr l) :=
          Finset.sum_le_sum (fun l _ => Nat.mul_pos (hic l) (hjr l))
      _ ≤ ∑ l, ∑ i, ∑ j, A i l * B l j := Finset.sum_le_sum (fun l _ =>
          (Finset.single_le_sum (f := fun j => A (ic l) l * B l j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ (jr l))).trans
          (Finset.single_le_sum (f := fun i => ∑ j, A i l * B l j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ (ic l))))
      _ = T := by
          rw [hT]
          simp only [hG]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
  have hA : ∀ i l, A i l ≤ T := by
    intro i l
    calc A i l ≤ A i l * B l (jr l) := Nat.le_mul_of_pos_right _ (hjr l)
      _ ≤ ∑ l', A i l' * B l' (jr l) :=
          Finset.single_le_sum (f := fun l' => A i l' * B l' (jr l)) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ l)
      _ = G i (jr l) := (hG _ _).symm
      _ ≤ T := hGle _ _
  have hB : ∀ l j, B l j ≤ T := by
    intro l j
    calc B l j ≤ A (ic l) l * B l j := Nat.le_mul_of_pos_left _ (hic l)
      _ ≤ ∑ l', A (ic l) l' * B l' j :=
          Finset.single_le_sum (f := fun l' => A (ic l) l' * B l' j) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ l)
      _ = G (ic l) j := (hG _ _).symm
      _ ≤ T := hGle _ _
  exact Set.mem_iUnion₂.2 ⟨q, hq, ⟨(A, B), ⟨hA, hB⟩, rfl⟩⟩
