import OMAStatements.S_mo_135115
import Mathlib

/-!
Over a field each quotient map V d → V d ⧸ I d has a linear section σ d. Set
q s := mkQ ∘ b s ∘ (σ, ..., σ), multilinear by construction. Expanding b s (v + (w - v)) over
subsets shows b s w - b s v ∈ I when every w i - v i ∈ I, which gives the descent formula.
Then by induction on expressions, eval q y a = mkQ (eval b (σ ∘ y) a), so laws descend.
-/

open OMA.S_mo_135115 in
theorem OMA.solution : type_of% @OMA.S_mo_135115.main := by
  intro D S K n src dst _ V _ _ b I hI
  have hsec : ∀ d, ∃ σ : (V d ⧸ I d) →ₗ[K] V d, (I d).mkQ.comp σ = LinearMap.id := fun d =>
    (I d).mkQ.exists_rightInverse_of_surjective (I d).range_mkQ
  choose σ hσ using hsec
  have hσ' : ∀ d (z : V d ⧸ I d), Submodule.Quotient.mk (σ d z) = z := fun d z => by
    rw [← Submodule.mkQ_apply]
    exact LinearMap.congr_fun (hσ d) z
  have key : ∀ s (v w : (i : Fin (n s)) → V (src s i)), (∀ i, w i - v i ∈ I _) →
      b s w - b s v ∈ I _ := by
    classical
    intro s v w h
    have hw : w = v + (w - v) := by abel
    rw [hw, (b s).map_add_univ, ← Finset.sum_erase_add _ _ (Finset.mem_univ Finset.univ),
      Finset.piecewise_univ, add_sub_cancel_right]
    refine Submodule.sum_mem _ fun t ht => ?_
    have htu : t ≠ Finset.univ := Finset.ne_of_mem_erase ht
    obtain ⟨i, hi⟩ := not_forall.1 (fun h' => htu (Finset.eq_univ_iff_forall.2 h'))
    refine hI s _ i ?_
    rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
    exact h i
  let q : Ops K (fun d => V d ⧸ I d) n src dst := fun s =>
    (I (dst s)).mkQ.compMultilinearMap ((b s).compLinearMap fun i => σ (src s i))
  have h1 : ∀ s v, q s (fun i => (I _).mkQ (v i)) = (I _).mkQ (b s v) := by
    intro s v
    show (I _).mkQ (b s (fun i => σ _ ((I _).mkQ (v i)))) = (I _).mkQ (b s v)
    simp only [Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    exact key s v _ fun i => (Submodule.Quotient.eq _).1 (hσ' _ _)
  refine ⟨q, h1, ?_⟩
  intro d a c hac y
  have hev : ∀ d (a : Expr n src dst K d),
      eval q y a = (I d).mkQ (eval b (fun d i => σ d (y d i)) a) := by
    intro d a
    induction a with
    | var d i => exact (LinearMap.congr_fun (hσ d) (y d i)).symm
    | zero d => simp only [eval, map_zero]
    | @add d a c iha ihc => simp only [eval, iha, ihc, map_add]
    | @scale d k a iha => simp only [eval, iha, map_smul]
    | op s f ih =>
      simp only [eval, ih]
      exact h1 s _
  rw [hev, hev, hac]
