import OMAStatements.S_mo_247897
import Mathlib

/-!
Part 1: each non-root vertex contributes an edge between distinct points, so the cost is at least
(n-1) δ; the star tree at vertex 0 gives the upper bound, since D i 0 is one of the summands.
Part 2: an explicit ultrametric on five points with blocks {0,1} and {2,3,4}; all claims are
finite checks done by decide.
-/

theorem OMA.solution : type_of% @OMA.S_mo_247897.main := by
  refine ⟨?_, ?_⟩
  · rintro n d D K δ m hD - hdD hK hδ ⟨e, p, hp, hcost⟩ hmin
    cases n with
    | zero =>
      simp [OMA.S_mo_247897.cost] at hcost
      subst hcost
      simp
    | succ k =>
      constructor
      · have hle : ∀ i : Fin k, δ ≤ d (e i.succ) (e (p i.succ)) := fun i =>
          hδ _ _ (fun h => (ne_of_lt (hp i.succ (by simp))) (e.injective h).symm)
        have hsum : ∑ _i : Fin k, δ ≤ ∑ i : Fin k, d (e i.succ) (e (p i.succ)) :=
          Finset.sum_le_sum fun i _ => hle i
        rw [← hcost]
        simpa [OMA.S_mo_247897.cost, Fin.sum_univ_succ] using hsum
      · have h1 := hmin 1 (fun _ => 0)
          (fun i hi => (Fin.pos_iff_ne_zero' i).mpr (fun h => hi (by simp [h])))
        refine h1.trans ?_
        unfold OMA.S_mo_247897.cost
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        split_ifs with hi
        · exact mul_nonneg hK (Finset.sum_nonneg fun j _ => hD i j)
        · have hpos : (0 : Fin (k + 1)) < i := (Fin.pos_iff_ne_zero' i).mpr (fun h => hi (by simp [h]))
          refine le_trans (hdD i 0) ?_
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => D i j)
            (fun j _ => hD i j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩)) hK
  · let d : Fin 5 → Fin 5 → ℕ := fun i j =>
      (![![0, 2, 10, 10, 10], ![2, 0, 10, 10, 10], ![10, 10, 0, 5, 6], ![10, 10, 5, 0, 6],
        ![10, 10, 6, 6, 0]] : Fin 5 → Fin 5 → ℕ) i j
    have key : ∀ a b c x : Fin 5, OMA.S_mo_247897.distinct4 a b c x →
        ∃ p q, OMA.S_mo_247897.tree4 d a b c x p q ≤ 21 := by
      decide +kernel
    refine ⟨d, by decide +kernel, by decide +kernel, {0, 2, 3, 4}, {0, 1, 2, 4}, 21, 18,
      ⟨⟨2, 3, 4, 0, 0, 0, by decide +kernel⟩, by decide +kernel⟩,
      ⟨⟨0, 1, 2, 4, 0, 2, by decide +kernel⟩, by decide +kernel⟩, by decide, ?_,
      0, 2, 3, 4, 0, 2, 4, 1, by decide +kernel, by decide +kernel, by decide +kernel,
      by decide +kernel, by decide +kernel, by decide +kernel⟩
    rintro u h ⟨⟨a, b, c, x, -, -, hdist, hu, -⟩, hmin⟩
    obtain ⟨p, q, hle⟩ := key a b c x hdist
    exact (hmin a b c x p q hdist hu).trans hle
