import OMAStatements.S_arxiv_2401_01315
import Mathlib

/-!
Let `N = ker φ = range ι` (finite, of order at most `|F|`), `P = φ⁻¹(S)` (index `i`) and `K` the
kernel of the conjugation action `G → Aut N`. Automorphisms of `N` fix `1`, so `Aut N` embeds in
the permutations of `N \ {1}` and `[G : K] ≤ (|N| - 1)! ≤ (|F| - 1)!`. Take `T = P ⊓ K`. The
restriction of `φ` maps `T` to `S`, so the `n`-th derived subgroup of `T` lies in `N`; since `T`
centralises `N`, that subgroup is abelian and the `(n+1)`-st derived subgroup is trivial.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_01315.main := by
  intro F G H _ _ _ _ ι φ hφ h n i ⟨S, hSi, hS⟩
  have hNf : Finite φ.ker := by
    rw [← h]
    exact Finite.of_surjective _ ι.rangeRestrict_surjective
  have hNcard : Nat.card φ.ker ≤ Nat.card F := by
    rw [← h]
    exact Nat.card_le_card_of_surjective _ ι.rangeRestrict_surjective
  refine ⟨S.comap φ ⊓ (MulAut.conjNormal (H := φ.ker)).ker, ?_, ?_⟩
  · have hP : (S.comap φ).index = i := by
      rw [Subgroup.index_comap_of_surjective S hφ, hSi]
    have hK : (MulAut.conjNormal (H := φ.ker)).ker.index ≤ (Nat.card F - 1).factorial := by
      calc (MulAut.conjNormal (H := φ.ker)).ker.index
          = Nat.card (MulAut.conjNormal (H := φ.ker)).range := Subgroup.index_ker _
        _ ≤ Nat.card (Equiv.Perm ↥(({1}ᶜ : Set φ.ker))) := by
          apply Nat.card_le_card_of_injective
            (fun g => Equiv.Perm.subtypePerm (g.1 : MulAut φ.ker).toEquiv (fun x => by simp))
          intro g1 g2 hg
          apply Subtype.ext
          apply MulEquiv.ext
          intro x
          by_cases hx : x = 1
          · rw [hx, map_one, map_one]
          · exact congrArg Subtype.val (Equiv.ext_iff.1 hg ⟨x, hx⟩)
        _ = (Nat.card φ.ker - 1).factorial := by
          rw [Nat.card_perm, Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_singleton]
        _ ≤ (Nat.card F - 1).factorial := Nat.factorial_le (by omega)
    calc (S.comap φ ⊓ (MulAut.conjNormal (H := φ.ker)).ker).index
        ≤ (S.comap φ).index * (MulAut.conjNormal (H := φ.ker)).ker.index :=
          Subgroup.index_inf_le
      _ ≤ i * (Nat.card F - 1).factorial := by
          rw [hP]
          exact Nat.mul_le_mul_left _ hK
  · set T := S.comap φ ⊓ (MulAut.conjNormal (H := φ.ker)).ker with hT
    let f : T →* S := (φ.comp T.subtype).codRestrict S (fun t => (Subgroup.mem_inf.1 t.2).1)
    have hD : ∀ x ∈ derivedSeries T n, (x : G) ∈ φ.ker := by
      intro x hx
      have h1 : f x ∈ derivedSeries S n :=
        map_derivedSeries_le_derivedSeries f n (Subgroup.mem_map_of_mem f hx)
      rw [hS, Subgroup.mem_bot] at h1
      rw [MonoidHom.mem_ker]
      exact congrArg Subtype.val h1
    rw [derivedSeries_succ, Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x hx
    rw [Subgroup.mem_centralizer_iff]
    intro y _
    have hyK : (y : G) ∈ (MulAut.conjNormal (H := φ.ker)).ker := (Subgroup.mem_inf.1 y.2).2
    rw [MonoidHom.mem_ker] at hyK
    have hc : (y : G) * x * (y : G)⁻¹ = x := by
      have := congrArg (fun σ : MulAut φ.ker => ((σ ⟨x, hD x hx⟩ : φ.ker) : G)) hyK
      simpa [MulAut.conjNormal_apply] using this
    rw [mul_inv_eq_iff_eq_mul] at hc
    exact Subtype.ext hc
