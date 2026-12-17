import OMAStatements.S_mo_284348
import Mathlib

/-!
Restrict the automorphism to the stable subspace. Finite dimension gives
surjectivity, and the determinant expansions have only three possible sizes.
-/

open OMA.S_mo_284348 Module in
theorem OMA.solution : type_of% @OMA.S_mo_284348.main := by
  intro V _ _ _ dimV ι I N F hi hn
  obtain ⟨c,hc⟩ := hn
  let W := fixedKernel I N
  have stable : ∀ x ∈ W, F x ∈ W := by
    intro x hx
    refine ⟨by rw [hc, hx.1, map_zero, smul_zero], fun i => ?_⟩
    obtain ⟨j,hj⟩ := hi i
    rw [hj, hx.2 j]
  let L : W →ₗ[ℂ] W := F.toLinearMap.restrict stable
  have inj : Function.Injective L := fun _ _ h =>
    Subtype.ext (F.injective (congrArg Subtype.val h))
  let T := LinearEquiv.ofBijective L ⟨inj, LinearMap.injective_iff_surjective.mp inj⟩
  refine ⟨T, fun _ => rfl, ?_⟩
  intro n b A
  have hn : Module.finrank ℂ W = n := (Module.finrank_eq_card_basis b).trans (Fintype.card_fin n)
  have le : n ≤ 2 := by rw [← hn, ← dimV]; exact W.finrank_le
  have hd : A.det ≠ 0 := by
    unfold A
    rw [LinearMap.det_toMatrix]
    exact T.isUnit_det'.ne_zero
  refine ⟨le, ?_, hd, ?_⟩
  · constructor
    · intro he
      have top : W = ⊤ := Submodule.eq_top_of_finrank_eq (hn.trans (he.trans dimV.symm))
      have allx (x : V) : x ∈ W := by rw [top]; exact Submodule.mem_top
      exact ⟨LinearMap.ext fun x => (allx x).1, fun i => LinearMap.ext fun x => (allx x).2 i⟩
    · rintro ⟨hN,hI⟩
      have top : W = ⊤ := eq_top_iff.mpr fun x _ =>
        ⟨by rw [hN]; rfl, fun i => by rw [hI]; rfl⟩
      rw [← hn, top, finrank_top, dimV]
  · suffices ∀ (k : ℕ), k ≤ 2 → ∀ M : Matrix (Fin k) (Fin k) ℂ, M.det ≠ 0 →
        (∀ t : ℂ, (1 - t • M).det =
          1 - M.trace * t + (if k = 2 then M.det else 0) * t^2) ∧
        (k = 0 → M.trace = 0) ∧ (k = 1 → M.trace ≠ 0) from this n le A hd
    intro k hk M hm
    interval_cases k
    · simp [Matrix.trace]
    · simp [Matrix.trace] at hm ⊢
      exact ⟨fun t => by ring, hm⟩
    · simp [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]
      intro t
      ring

