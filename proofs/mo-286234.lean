import OMAStatements.S_mo_286234
import Mathlib

/-!
Send a point of minimal period n to its orbit. The fibre over the orbit of x₀ consists of the
points f^[k] x₀ with k < n: these have the same minimal period and the same orbit, they are pairwise
distinct since k is below the minimal period, and every point of minimal period n with the same
orbit lies in the orbit of x₀. So every fibre is equivalent to Fin n, and the sigma type over the
orbits becomes a product.
-/

open OMA.S_mo_286234 Function in
theorem OMA.solution : type_of% @OMA.S_mo_286234.main := by
  intro f n hn
  have hper : ∀ x : ℕ+, minimalPeriod f x = n → x ∈ periodicPts f := by
    intro x hx
    apply minimalPeriod_pos_iff_mem_periodicPts.mp
    rw [hx]
    exact hn
  have fib : ∀ o : InvariantOrbits f n,
      Nonempty ({a : {x : ℕ+ // minimalPeriod f x = n} //
        (⟨periodicOrbit f a.1, a, rfl⟩ : InvariantOrbits f n) = o} ≃ Fin n) := by
    rintro ⟨o, x₀, rfl⟩
    have hx0 := hper x₀.1 x₀.2
    refine ⟨(Equiv.ofBijective (fun k : Fin n =>
      ⟨⟨f^[k] x₀.1, (minimalPeriod_apply_iterate hx0 k).trans x₀.2⟩,
        Subtype.ext (periodicOrbit_apply_iterate_eq hx0 k)⟩) ⟨?_, ?_⟩).symm⟩
    · intro k l h
      have h' : f^[(k : ℕ)] x₀.1 = f^[(l : ℕ)] x₀.1 := congrArg (fun a => a.1.1) h
      have hk : (k : ℕ) < minimalPeriod f x₀.1 := by
        rw [x₀.2]
        exact k.2
      have hl : (l : ℕ) < minimalPeriod f x₀.1 := by
        rw [x₀.2]
        exact l.2
      exact Fin.ext ((iterate_eq_iterate_iff_of_lt_minimalPeriod hk hl).mp h')
    · rintro ⟨⟨a, ha⟩, hao⟩
      have ho : periodicOrbit f a = periodicOrbit f x₀.1 := congrArg Subtype.val hao
      have hm : a ∈ periodicOrbit f x₀.1 := ho ▸ self_mem_periodicOrbit (hper a ha)
      simp only [periodicOrbit, Cycle.mem_coe_iff, List.mem_map, List.mem_range] at hm
      obtain ⟨k, hk, hka⟩ := hm
      rw [x₀.2] at hk
      refine ⟨⟨k, hk⟩, ?_⟩
      apply Subtype.ext
      apply Subtype.ext
      exact hka
  exact ⟨(Equiv.sigmaFiberEquiv (fun a : {x : ℕ+ // minimalPeriod f x = n} =>
      (⟨periodicOrbit f a.1, a, rfl⟩ : InvariantOrbits f n))).symm.trans
    ((Equiv.sigmaCongrRight fun o => Classical.choice (fib o)).trans (Equiv.sigmaEquivProd _ _))⟩
