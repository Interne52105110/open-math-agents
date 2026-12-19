import OMAStatements.S_mo_326956
import Mathlib

/-!
Let `P` be the product of the modules `M j n` for `n ≤ N`. By Schur's lemma and the
non-isomorphism hypothesis, the projection of `P` onto the factor `M i 0` commutes with every
`A`-endomorphism of `P`. The Jacobson density theorem (applied to a `ℂ`-basis of `P`) gives
`r i : A` acting as this projection, i.e. as the identity on `M i 0` and as zero on every
other factor. Take `v i` a preimage of `r i` under `q`; the traces are then `δ`-values.
-/

theorem OMA.solution : type_of% @OMA.S_mo_326956.main := by
  intro N ι _ _ V A _ _ q M _ _ _ _ _ hq hS0 hS hiso
  have key : ∀ i : ι, ∃ r : A, ∀ (a : ι × Fin (N + 1)) (m : M a.1 a.2),
      r • m = if a = (i, ⟨0, Nat.succ_pos N⟩) then m else 0 := by
    intro i
    have hSi := hS0 i
    have hz : ∀ (a : ι × Fin (N + 1)) (φ : M i 0 →ₗ[A] M a.1 a.2),
        a ≠ (i, ⟨0, Nat.succ_pos N⟩) → φ = 0 := by
      intro a φ ha
      by_contra hφ
      rcases hS a.1 a.2 (Nat.lt_succ_iff.mp a.2.isLt) with hs | hs
      · have hb := LinearMap.bijective_of_ne_zero hφ
        obtain ⟨h1, h2⟩ := hiso i a.1 a.2 (Nat.lt_succ_iff.mp a.2.isLt)
          ⟨LinearEquiv.ofBijective φ hb⟩
        exact ha (Prod.ext h1.symm (Fin.ext h2))
      · apply hφ
        refine LinearMap.ext fun x => ?_
        exact @Subsingleton.elim _ hs _ _
    have hz' : ∀ (a : ι × Fin (N + 1)) (φ : M a.1 a.2 →ₗ[A] M i 0),
        a ≠ (i, ⟨0, Nat.succ_pos N⟩) → φ = 0 := by
      intro a φ ha
      by_contra hφ
      rcases hS a.1 a.2 (Nat.lt_succ_iff.mp a.2.isLt) with hs | hs
      · have hb := LinearMap.bijective_of_ne_zero hφ
        obtain ⟨h1, h2⟩ := hiso i a.1 a.2 (Nat.lt_succ_iff.mp a.2.isLt)
          ⟨(LinearEquiv.ofBijective φ hb).symm⟩
        exact ha (Prod.ext h1.symm (Fin.ext h2))
      · apply hφ
        refine LinearMap.ext fun x => ?_
        rw [@Subsingleton.elim _ hs x 0, map_zero, LinearMap.zero_apply]
    let f : Module.End (Module.End A (∀ a : ι × Fin (N + 1), M a.1 a.2))
        (∀ a : ι × Fin (N + 1), M a.1 a.2) :=
      { toFun := fun x => Pi.single (i, ⟨0, Nat.succ_pos N⟩) (x (i, ⟨0, Nat.succ_pos N⟩))
        map_add' := fun x y => Pi.single_add _ _ _
        map_smul' := by
          intro g x
          rw [Module.End.smul_def, RingHom.id_apply, Module.End.smul_def]
          have c1 : ∀ v : M i 0, g (Pi.single (i, ⟨0, Nat.succ_pos N⟩) v) =
              Pi.single (i, ⟨0, Nat.succ_pos N⟩)
                ((g (Pi.single (i, ⟨0, Nat.succ_pos N⟩) v)) (i, ⟨0, Nat.succ_pos N⟩)) := by
            intro v
            funext a
            by_cases ha : a = (i, ⟨0, Nat.succ_pos N⟩)
            · subst ha
              rw [Pi.single_eq_same]
            · rw [Pi.single_eq_of_ne ha]
              exact LinearMap.congr_fun (hz a ((LinearMap.proj a).comp
                (g.comp (LinearMap.single A _ (i, ⟨0, Nat.succ_pos N⟩)))) ha) v
          have c2 : ∀ y : (∀ a : ι × Fin (N + 1), M a.1 a.2),
              y (i, ⟨0, Nat.succ_pos N⟩) = 0 → (g y) (i, ⟨0, Nat.succ_pos N⟩) = 0 := by
            intro y hy
            rw [← Finset.univ_sum_single y, map_sum, Finset.sum_apply]
            apply Finset.sum_eq_zero
            intro a _
            by_cases ha : a = (i, ⟨0, Nat.succ_pos N⟩)
            · subst ha
              rw [hy, Pi.single_zero, map_zero, Pi.zero_apply]
            · exact LinearMap.congr_fun (hz' a ((LinearMap.proj (i, ⟨0, Nat.succ_pos N⟩)).comp
                (g.comp (LinearMap.single A _ a))) ha) (y a)
          rw [c1 (x (i, ⟨0, Nat.succ_pos N⟩))]
          congr 1
          have hx : x = Pi.single (i, ⟨0, Nat.succ_pos N⟩) (x (i, ⟨0, Nat.succ_pos N⟩)) +
              (x - Pi.single (i, ⟨0, Nat.succ_pos N⟩) (x (i, ⟨0, Nat.succ_pos N⟩))) :=
            (add_sub_cancel _ _).symm
          conv_lhs => rw [hx]
          rw [map_add, Pi.add_apply, add_eq_left]
          apply c2
          rw [Pi.sub_apply, Pi.single_eq_same, sub_self] }
    obtain ⟨r, hlin⟩ : ∃ r : A, (LinearMap.single ℂ (fun a : ι × Fin (N + 1) => M a.1 a.2)
        (i, ⟨0, Nat.succ_pos N⟩)).comp
          (LinearMap.proj (φ := fun a : ι × Fin (N + 1) => M a.1 a.2)
            (i, ⟨0, Nat.succ_pos N⟩)) =
        DistribSMul.toLinearMap ℂ (∀ a : ι × Fin (N + 1), M a.1 a.2) r := by
      classical
      obtain ⟨r, hr⟩ := jacobson_density f
        (Finset.univ.image (Module.finBasis ℂ (∀ a : ι × Fin (N + 1), M a.1 a.2)))
      exact ⟨r, (Module.finBasis ℂ _).ext fun k =>
        hr _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))⟩
    refine ⟨r, fun a m => ?_⟩
    have h0 := congrFun (LinearMap.congr_fun hlin
      (Pi.single a m : ∀ b : ι × Fin (N + 1), M b.1 b.2)) a
    change (Pi.single (i, ⟨0, Nat.succ_pos N⟩)
        ((Pi.single a m : ∀ b : ι × Fin (N + 1), M b.1 b.2) (i, ⟨0, Nat.succ_pos N⟩)) :
          ∀ b : ι × Fin (N + 1), M b.1 b.2) a =
      (r • (Pi.single a m : ∀ b : ι × Fin (N + 1), M b.1 b.2)) a at h0
    rw [Pi.smul_apply, Pi.single_eq_same] at h0
    split_ifs with h
    · subst h
      rw [Pi.single_eq_same, Pi.single_eq_same] at h0
      exact h0.symm
    · rw [Pi.single_eq_of_ne h] at h0
      exact h0.symm
  choose r hr using key
  choose v hv using fun i => hq (r i)
  have h1 : ∀ i j n, n ≤ N →
      OMA.S_mo_326956.coeff q M j n (v i) = if i = j ∧ n = 0 then 1 else 0 := by
    intro i j n hn
    unfold OMA.S_mo_326956.coeff
    rw [hv i]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      have e1 : DistribSMul.toLinearMap ℂ (M i 0) (r i) = LinearMap.id := by
        refine LinearMap.ext fun m => ?_
        have h2 := hr i (i, ⟨0, Nat.succ_pos N⟩) m
        rw [if_pos rfl] at h2
        exact h2
      rw [e1, LinearMap.trace_id]
      have := IsSimpleModule.nontrivial A (M i 0)
      have hpos : 0 < Module.finrank ℂ (M i 0) := Module.finrank_pos
      exact div_self (Nat.cast_ne_zero.mpr hpos.ne')
    · have e0 : DistribSMul.toLinearMap ℂ (M j n) (r i) = 0 := by
        refine LinearMap.ext fun m => ?_
        have h2 := hr i (j, ⟨n, Nat.lt_succ_of_le hn⟩) m
        rw [if_neg] at h2
        · exact h2
        · intro he
          apply h
          simp only [Prod.mk.injEq, Fin.mk.injEq] at he
          exact ⟨he.1.symm, he.2⟩
      rw [e0, map_zero, zero_div]
  refine ⟨v, h1, fun i j n m hn hm => ?_⟩
  rw [Finset.sum_eq_single i]
  · rw [h1 i i n hn, h1 i j m hm]
    split_ifs <;> simp_all
  · intro b _ hb
    rw [h1 b i n hn, if_neg (fun h => hb h.1), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h
