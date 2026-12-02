import OMAStatements.S_mo_226377
import Mathlib

/-!
By induction on the tree, the masses are nonnegative, they sum to one, and the sum of the masses
weighted by any reward equals the weighted traversal of the tree; this gives the first part.
For the second part take, for two items, the tree asking once and the tree taking the majority
of three answers. Both are correct, and evaluating the traversal for the two input orders gives
the expectations `1 - p` and `1 - 3 p^2 + 2 p^3`, whose difference is `p (1 - p) (1 - 2 p)`.
-/

open OMA.S_mo_226377 in
private lemma mo_226377_mass_nonneg {n : ℕ} (rank : Order n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (out : Order n) : ∀ A : Tree n, 0 ≤ A.mass rank p out := by
  intro A
  induction A with
  | leaf _ =>
    simp only [Tree.mass]
    split_ifs
    · exact zero_le_one
    · exact le_refl 0
  | ask _ _ _ _ _ ihy ihn =>
    simp only [Tree.mass]
    split_ifs
    · exact add_nonneg (mul_nonneg (by linarith) ihy) (mul_nonneg hp0 ihn)
    · exact add_nonneg (mul_nonneg hp0 ihy) (mul_nonneg (by linarith) ihn)

open OMA.S_mo_226377 in
private lemma mo_226377_mass_sum {n : ℕ} (rank : Order n) (p : ℝ) :
    ∀ A : Tree n, ∑ out, A.mass rank p out = 1 := by
  intro A
  induction A with
  | leaf _ =>
    simp [Tree.mass]
  | ask _ _ _ _ _ ihy ihn =>
    simp only [Tree.mass]
    split_ifs
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ihy, ihn]
      ring
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ihy, ihn]
      ring

open OMA.S_mo_226377 in
private lemma mo_226377_traverse {n : ℕ} (rank : Order n) (p : ℝ) (r : Order n → ℝ) :
    ∀ A : Tree n, ∑ out, A.mass rank p out * r out = A.traverse rank p r := by
  intro A
  induction A with
  | leaf _ =>
    simp [Tree.mass, OMA.S_mo_226377.Tree.traverse]
  | ask _ _ _ _ _ ihy ihn =>
    simp only [Tree.mass, OMA.S_mo_226377.Tree.traverse]
    split_ifs
    · rw [← ihy, ← ihn, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun out _ => ?_)
      ring
    · rw [← ihy, ← ihn, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun out _ => ?_)
      ring

open OMA.S_mo_226377 in
theorem OMA.solution : type_of% @OMA.S_mo_226377.main := by
  refine ⟨?_, .ask 0 1 (by decide) (.leaf 1) (.leaf (Equiv.swap 0 1)),
    .ask 0 1 (by decide)
      (.ask 0 1 (by decide) (.leaf 1)
        (.ask 0 1 (by decide) (.leaf 1) (.leaf (Equiv.swap 0 1))))
      (.ask 0 1 (by decide)
        (.ask 0 1 (by decide) (.leaf 1) (.leaf (Equiv.swap 0 1)))
        (.leaf (Equiv.swap 0 1))), ?_, ?_, ?_⟩
  · intro n m _ A _ p hp0 hp1
    refine ⟨fun rank => ⟨fun out => mo_226377_mass_nonneg rank p hp0 hp1 out A,
      mo_226377_mass_sum rank p A⟩, ?_⟩
    unfold expected
    congr 1
    exact Finset.sum_congr rfl (fun rank _ => mo_226377_traverse rank p _ A)
  · unfold Correct
    decide +kernel
  · unfold Correct
    decide +kernel
  · intro p hp0 hp1
    have hsum : ∀ f : Order 2 → ℝ, ∑ rank, f rank = f 1 + f (Equiv.swap 0 1) := by
      intro f
      rw [show (Finset.univ : Finset (Order 2)) = {1, Equiv.swap 0 1} from by decide +kernel]
      exact Finset.sum_pair (by decide +kernel)
    have hcard : Fintype.card (Order 2) = 2 := by decide +kernel
    have hE : ∀ T : Tree 2, expected T 1 p =
        (T.traverse 1 p (fun out => (overlap 1 1 out : ℝ)) +
          T.traverse (Equiv.swap 0 1) p
            (fun out => (overlap 1 (Equiv.swap 0 1) out : ℝ))) / 2 := by
      intro T
      unfold expected
      rw [hcard, hsum, mo_226377_traverse, mo_226377_traverse, Nat.cast_ofNat]
    have c1 : (1 : Order 2) 0 < (1 : Order 2) 1 := by decide
    have c2 : ¬ ((Equiv.swap (0 : Fin 2) 1) 0 < (Equiv.swap (0 : Fin 2) 1) 1) := by decide
    have o11 : overlap 1 (1 : Order 2) (1 : Order 2) = 1 := by decide +kernel
    have o1s : overlap 1 (1 : Order 2) (Equiv.swap 0 1) = 0 := by decide +kernel
    have os1 : overlap 1 (Equiv.swap 0 1 : Order 2) (1 : Order 2) = 0 := by decide +kernel
    have oss : overlap 1 (Equiv.swap 0 1 : Order 2) (Equiv.swap 0 1) = 1 := by decide +kernel
    simp only [hE, OMA.S_mo_226377.Tree.traverse, c1, c2, ↓reduceIte, o11, o1s, os1, oss,
      Nat.cast_one, Nat.cast_zero]
    have key : 0 < p * (1 - p) * (1 - 2 * p) :=
      mul_pos (mul_pos hp0 (by linarith)) (by linarith)
    refine ⟨by ring, by ring, ?_⟩
    nlinarith [key]
