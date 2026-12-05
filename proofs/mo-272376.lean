import OMAStatements.S_mo_272376
import Mathlib

/-!
Lower bound: for each set S of top-degree words (degree s - 1), the functions vanishing
off S form a subspace; both shifts of such a function read it only in degree at most
s - 2, so they are 0 and the subspace is an ideal. Distinct S give distinct subspaces
(indicator functions), which gives 2 ^ (r ^ (s - 1)) ideals.
Upper bound: ideals inject into subspaces of V = (Word r s → K), each of which is the
range of a linear map V → V (a projection onto it), and there are q ^ (N * N) such maps
(matrices), where N is the number of words.
-/

open OMA.S_mo_272376 in
theorem OMA.solution : type_of% @OMA.S_mo_272376.main := by
  intro K _ _ r s hs
  have surjRange : Function.Surjective
      (fun φ : (Word r s → K) →ₗ[K] (Word r s → K) => LinearMap.range φ) := by
    intro U
    obtain ⟨q, hq⟩ := U.exists_isCompl
    refine ⟨U.subtype.comp (U.projectionOnto q hq), ?_⟩
    show LinearMap.range (U.subtype.comp (U.projectionOnto q hq)) = U
    rw [LinearMap.range_comp, Submodule.range_projectionOnto, Submodule.map_top,
      Submodule.range_subtype]
  have hfinMat : Finite (Matrix (Word r s) (Word r s) K) :=
    inferInstanceAs (Finite (Word r s → Word r s → K))
  have hfinLin : Finite ((Word r s → K) →ₗ[K] (Word r s → K)) :=
    Finite.of_equiv _ LinearMap.toMatrix'.symm.toEquiv
  have hfinSub : Finite (Submodule K (Word r s → K)) := Finite.of_surjective _ surjRange
  have hinj : Function.Injective
      (fun I : Ideals K r s => (Subtype.val I : Submodule K (Word r s → K))) :=
    fun _ _ h => Subtype.ext h
  have hfinId : Finite (Ideals K r s) := Finite.of_injective _ hinj
  constructor
  · obtain ⟨e, he, hedeg⟩ : ∃ e : (Fin (s - 1) → Fin r) → Word r s,
        Function.Injective e ∧ ∀ g, (e g).1.val = s - 1 :=
      ⟨fun g => ⟨⟨s - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩, g⟩,
        fun _ _ h => sigma_mk_injective h, fun _ => rfl⟩
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : Set (Fin (s - 1) → Fin r) → Submodule K (Word r s → K),
        ∀ S f, f ∈ Φ S ↔ ∀ w, w ∉ e '' S → f w = 0 :=
      ⟨fun S =>
        { carrier := {f | ∀ w, w ∉ e '' S → f w = 0}
          add_mem' := fun ha hb w hw => by rw [Pi.add_apply, ha w hw, hb w hw, add_zero]
          zero_mem' := fun _ _ => rfl
          smul_mem' := fun c _ hx w hw => by rw [Pi.smul_apply, hx w hw, smul_zero] },
        fun _ _ => Iff.rfl⟩
    have hnot : ∀ (S : Set (Fin (s - 1) → Fin r)) (w : Word r s), w.1.val < s - 1 →
        w ∉ e '' S := by
      rintro S w hw ⟨g, -, hg⟩
      have h3 : (e g).1.val = w.1.val := congrArg (fun x : Word r s => x.1.val) hg
      rw [hedeg] at h3
      omega
    have hshift : ∀ S f, f ∈ Φ S → ∀ a : Fin r, leftShift a f = 0 ∧ rightShift a f = 0 := by
      intro S f hf a
      rw [hΦ] at hf
      constructor
      · funext w
        rw [Pi.zero_apply]
        unfold leftShift
        have hw := (Finset.mem_Ico.mp w.1.property).2
        exact dite_eq_right_iff.mpr fun h1 => ite_eq_right_iff.mpr fun _ =>
          hf _ (hnot S _ (by dsimp only; omega))
      · funext w
        rw [Pi.zero_apply]
        unfold rightShift
        have hw := (Finset.mem_Ico.mp w.1.property).2
        exact dite_eq_right_iff.mpr fun h1 => ite_eq_right_iff.mpr fun _ =>
          hf _ (hnot S _ (by dsimp only; omega))
    let Ψ : Set (Fin (s - 1) → Fin r) → Ideals K r s := fun S =>
      Subtype.mk (Φ S) fun a f hf => by
        rw [(hshift S f hf a).1, (hshift S f hf a).2]
        exact ⟨zero_mem _, zero_mem _⟩
    have hsub : ∀ S S', Φ S = Φ S' → S ⊆ S' := by
      intro S S' hv g hg
      have hmem : Pi.single (e g) (1 : K) ∈ Φ S := by
        rw [hΦ]
        intro w hw
        have hne : w ≠ e g := by
          rintro rfl
          exact hw ⟨g, hg, rfl⟩
        rw [Pi.single_apply, if_neg hne]
      rw [hv, hΦ] at hmem
      by_contra hgn
      have hz := hmem (e g) (by
        rintro ⟨g', hg', heq⟩
        exact hgn (he heq ▸ hg'))
      rw [Pi.single_eq_same] at hz
      exact one_ne_zero hz
    have hΨ : Function.Injective Ψ := by
      intro S S' h
      have hv : Φ S = Φ S' :=
        congrArg (fun I : Ideals K r s => (Subtype.val I : Submodule K (Word r s → K))) h
      exact Set.Subset.antisymm (hsub _ _ hv) (hsub _ _ hv.symm)
    calc 2 ^ (r ^ (s - 1)) = Nat.card (Set (Fin (s - 1) → Fin r)) := by
          rw [Nat.card_eq_fintype_card, Fintype.card_set, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin]
      _ ≤ Nat.card (Ideals K r s) := Nat.card_le_card_of_injective Ψ hΨ
  · have hW : Nat.card (Word r s) = ∑ d ∈ Finset.Ico 2 s, r ^ d := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp only [Fintype.card_fun, Fintype.card_fin]
      exact Finset.sum_coe_sort (Finset.Ico 2 s) (fun d => r ^ d)
    calc Nat.card (Ideals K r s) ≤ Nat.card (Submodule K (Word r s → K)) :=
          Nat.card_le_card_of_injective _ hinj
      _ ≤ Nat.card ((Word r s → K) →ₗ[K] (Word r s → K)) :=
          Nat.card_le_card_of_surjective _ surjRange
      _ = Nat.card (Matrix (Word r s) (Word r s) K) := Nat.card_congr LinearMap.toMatrix'.toEquiv
      _ = Nat.card (Word r s → Word r s → K) := rfl
      _ = Nat.card K ^ ((∑ d ∈ Finset.Ico 2 s, r ^ d) ^ 2) := by
          rw [Nat.card_fun, Nat.card_fun, ← pow_mul, sq, hW]
