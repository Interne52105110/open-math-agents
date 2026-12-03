import OMAStatements.S_mo_332079
import Mathlib

/-!
The projective space has (|V| - 1)/(q - 1) points. Here |V| = q ^ #OffLine * |ker E|, with
#OffLine = (d+1).choose 2, and by rank-nullity plus Lagrange interpolation (E surjective when
#s <= b) or the root bound (E injective when b < #s), |ker E| = q ^ (b - #s).
-/

open OMA.S_mo_332079 in
theorem OMA.solution : type_of% @OMA.S_mo_332079.main := by
  intro K _ _ d s infinity
  classical
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (n - i) = (n + 1).choose 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ', show (n + 1 + 1).choose 2 = (n + 1).choose 1 + (n + 1).choose 2
        from Nat.choose_succ_succ (n + 1) 1, Nat.choose_one_right, ← ih]
      simp only [Nat.add_sub_add_right, Nat.sub_zero]
      omega
  have hoff : Nat.card (OffLine d) = (d + 1).choose 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun j => d - j) d, hsum]
  have hker : ∀ b : ℕ, Nat.card (LinearMap.ker (evalPoints K s b)) = Nat.card K ^ (b - s.card) := by
    intro b
    have hfin : Module.Finite K (Polynomial.degreeLT K b) :=
      Module.Finite.equiv (Polynomial.degreeLTEquiv K b).symm
    have hfr : Module.finrank K (Polynomial.degreeLT K b) = b :=
      (Polynomial.degreeLTEquiv K b).finrank_eq.trans (Module.finrank_fin_fun K)
    have hrn := (evalPoints K s b).finrank_range_add_finrank_ker
    have hfk : Module.Finite K (LinearMap.ker (evalPoints K s b)) :=
      FiniteDimensional.finiteDimensional_submodule _
    rw [Module.natCard_eq_pow_finrank (K := K) (V := LinearMap.ker (evalPoints K s b))]
    congr 1
    rcases le_or_gt s.card b with h | h
    · have hsurj : Function.Surjective (evalPoints K s b) := by
        intro t
        refine ⟨⟨Lagrange.interpolate s id (fun y : K => if hy : y ∈ s then t ⟨y, hy⟩ else 0), ?_⟩, ?_⟩
        · rw [Polynomial.mem_degreeLT]
          exact lt_of_lt_of_le (Lagrange.degree_interpolate_lt _ (fun _ _ _ _ e => e))
            (by exact_mod_cast h)
        · funext x
          have key := Lagrange.eval_interpolate_at_node
            (fun y : K => if hy : y ∈ s then t ⟨y, hy⟩ else 0) (s := s) (v := id)
            (fun _ _ _ _ e => e) x.2
          exact key.trans (dif_pos x.2)
      have hr : Module.finrank K (LinearMap.range (evalPoints K s b)) = s.card := by
        rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
        simp
      omega
    · have hb : LinearMap.ker (evalPoints K s b) = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        intro p hp
        rcases eq_or_ne p.val 0 with h0 | h0
        · exact Subtype.ext h0
        · exfalso
          apply h0
          apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p.val s
          · intro i hi
            exact congrFun hp ⟨i, hi⟩
          · have := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr (Polynomial.mem_degreeLT.mp p.2)
            omega
      have := Submodule.finrank_eq_zero.mpr hb
      omega
  have hV : Nat.card (CurveForms K d s infinity) =
      Nat.card K ^ ((d + 1).choose 2 + (d + 1 - (s.card + infinity.toNat))) := by
    rw [Nat.card_prod, Nat.card_fun, hoff, hker, ← pow_add]
    congr 2
    omega
  rw [Projectivization.card'', hV]
