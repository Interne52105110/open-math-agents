import OMAStatements.S_mo_398465
import Mathlib

/-!
The spheres of dimension n + 1 (n a natural number) give infinitely many pairwise distinct
classes (the dimension is part of the equivalence relation), each symmetric through the
antipodal map, which generates a subgroup of order two. Adding N * base.card + 1 of them to
`base` gives a sample whose non-symmetric members all lie in `base`.
-/

open OMA.S_mo_398465 in
open Metric in
theorem OMA.solution : type_of% @OMA.S_mo_398465.main := by
  classical
  have hconn : ∀ n : ℕ,
      ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) := by
    intro n
    apply isConnected_iff_connectedSpace.mp
    refine isConnected_sphere ?_ 0 zero_le_one
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + 1 + 1)
  have hsph : ∀ n : ℕ, ∃ G : Subgroup (sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1 ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1),
      Set.Finite (G : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1)) ∧ ∃ g ∈ G, g ≠ 1 := by
    intro n
    let g : sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1 ≃ₜ
        sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1 := Homeomorph.neg _
    have hgg : g * g = 1 := Homeomorph.ext fun x => neg_neg x
    have hginv : g⁻¹ = g := inv_eq_of_mul_eq_one_right hgg
    refine ⟨{ carrier := {1, g}, mul_mem' := ?_, one_mem' := Or.inl rfl, inv_mem' := ?_ },
      ?_, g, Or.inr rfl, ?_⟩
    · rintro a b (rfl | rfl) (rfl | rfl)
      · exact Or.inl (one_mul 1)
      · exact Or.inr (one_mul g)
      · exact Or.inr (mul_one g)
      · exact Or.inl hgg
    · rintro a (rfl | rfl)
      · exact Or.inl inv_one
      · exact Or.inr hginv
    · exact (Set.finite_singleton g).insert 1
    · intro h
      obtain ⟨v, hv⟩ := (NormedSpace.sphere_nonempty
        (x := (0 : EuclideanSpace ℝ (Fin (n + 1 + 1)))) (r := 1)).mpr zero_le_one
      have h1 := congrArg (fun f => ((f ⟨v, hv⟩ : sphere
        (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) : EuclideanSpace ℝ (Fin (n + 1 + 1)))) h
      change -v = v at h1
      have h2 : (2 : ℝ) • v = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h1]
        exact neg_add_cancel v
      have h3 := congrArg norm h2
      rw [norm_smul, mem_sphere_zero_iff_norm.mp hv, norm_zero] at h3
      norm_num at h3
  obtain ⟨X, hXdim, hXsym⟩ : ∃ X : ℕ → ManifoldData, (∀ n, (X n).dimension = n + 1) ∧
      ∀ n, Symmetric (Quotient.mk manifoldSetoid (X n)) :=
    ⟨fun n => {
        carrier := sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1
        topology := inferInstance
        dimension := n + 1
        compact := inferInstance
        connected := hconn n
        hausdorff := inferInstance
        secondCountable := inferInstance
        charted := inferInstance },
      fun _ => rfl, fun n => ⟨_, rfl, hsph n⟩⟩
  intro base N
  let cls : ℕ → Classes := fun n => Quotient.mk manifoldSetoid (X n)
  have hinj : Function.Injective cls := by
    intro a b hab
    obtain ⟨h, -⟩ := Quotient.exact hab
    rw [hXdim, hXdim] at h
    omega
  have hcard : ((Finset.range (N * base.card + 1)).image cls).card = N * base.card + 1 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  refine ⟨base ∪ (Finset.range (N * base.card + 1)).image cls, Finset.subset_union_left,
    ⟨cls 0, Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)⟩, ?_⟩
  refine le_trans (Nat.mul_le_mul_left N (Finset.card_le_card (t := base) ?_)) ?_
  · intro c hc
    rw [Finset.mem_filter] at hc
    rcases Finset.mem_union.mp hc.1 with h | h
    · exact h
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp h
      exact absurd (hXsym k) hc.2
  · have := Finset.card_le_card
      (Finset.subset_union_right : (Finset.range (N * base.card + 1)).image cls ⊆
        base ∪ (Finset.range (N * base.card + 1)).image cls)
    omega
