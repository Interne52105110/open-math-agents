import OMAStatements.S_mo_383304
import Mathlib

/-!
Transpose. In the product topology with G discrete, a sequence a of elements of ℕ → G tends
to 0 iff for each coordinate m, the sequence n ↦ a n m is eventually 0, i.e. has finite
support. So a ↦ (m ↦ finitely supported n ↦ a n m) is an additive isomorphism.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_383304.main := by
  intro G _ _ _
  have hiff : ∀ a : ℕ → ℕ → G, Tendsto a atTop (𝓝 0) ↔
      ∀ m, (Function.support fun n => a n m).Finite := fun a =>
    tendsto_pi_nhds.trans (forall_congr' fun m => by
      rw [nhds_discrete, tendsto_pure, ← Nat.cofinite_eq_atTop]
      exact Filter.eventually_cofinite)
  exact ⟨{ toFun := fun a m => Finsupp.ofSupportFinite (fun n => a.1 n m) ((hiff a.1).1 a.2 m)
           invFun := fun b => ⟨fun n m => b m n, (hiff _).2 fun m => (b m).hasFiniteSupport⟩
           left_inv := fun _ => rfl
           right_inv := fun _ => funext fun _ => Finsupp.ext fun _ => rfl
           map_add' := fun _ _ => funext fun _ => Finsupp.ext fun _ => rfl }⟩
