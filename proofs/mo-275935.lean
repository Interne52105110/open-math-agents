import OMAStatements.S_mo_275935
import Mathlib

/-!
For an r-set s, let E s be its set of C(r,2) pairs. A graph has s as a clique iff E s is
contained in its edge set. Under the binomial random graph law (a product of Bernoulli laws on
the non-diagonal pairs) this event is a cylinder set of probability p ^ #(E s). Writing the
number of r-cliques as a sum of indicators over r-sets and integrating gives the density
p ^ C(r,2). Convexity follows from the convexity of x ^ k on [0, 1].
-/

open MeasureTheory ProbabilityTheory unitInterval in
theorem OMA.solution : type_of% @OMA.S_mo_275935.main := by
  intro n r hrn
  obtain ⟨E, hE⟩ : ∃ E : Finset (Fin n) → Finset (Sym2 (Fin n)),
      ∀ s, E s = s.offDiag.image Sym2.mk.uncurry := ⟨_, fun _ => rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : Finset (Fin n) → Set (SimpleGraph (Fin n)),
      ∀ s, A s = {G | (E s : Set (Sym2 (Fin n))) ⊆ G.edgeSet} := ⟨_, fun _ => rfl⟩
  have hEdiag : ∀ s, ∀ e ∈ E s, ¬ e.IsDiag := by
    intro s e he
    rw [hE, Finset.mem_image] at he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
    rw [Finset.mem_offDiag] at hab
    exact fun h => hab.2.2 (Sym2.mk_isDiag_iff.1 h)
  have hA : ∀ (G : SimpleGraph (Fin n)) s, G ∈ A s ↔ G.IsClique (s : Set (Fin n)) := by
    intro G s
    rw [hAdef]
    constructor
    · intro h a ha b hb hab
      have hm : Sym2.mk a b ∈ (E s : Set (Sym2 (Fin n))) := by
        rw [Finset.mem_coe, hE]
        exact Finset.mem_image_of_mem _ (Finset.mem_offDiag.2 ⟨ha, hb, hab⟩)
      exact (SimpleGraph.mem_edgeSet G).1 (h hm)
    · intro h e he
      rw [Finset.mem_coe, hE, Finset.mem_image] at he
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := he
      rw [Finset.mem_offDiag] at hab
      exact (SimpleGraph.mem_edgeSet G).2 (h hab.1 hab.2.1 hab.2.2)
  have hmeas : ∀ s, MeasurableSet (A s) := by
    intro s
    rw [hAdef]
    exact SimpleGraph.measurable_edgeSet
      (Set.toFinite {t : Set (Sym2 (Fin n)) | (E s : Set (Sym2 (Fin n))) ⊆ t}).measurableSet
  have hμ : ∀ (p : I) s, SimpleGraph.binomialRandom (Fin n) p (A s) =
      (toNNReal p : ENNReal) ^ (E s).card := by
    intro p s
    have hset : {t ∈ SimpleGraph.edgeSet '' A s | t ⊆ (Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ} =
        {t ∈ {t : Set (Sym2 (Fin n)) | (E s : Set (Sym2 (Fin n))) ⊆ t} |
          t ⊆ (Sym2.diagSet : Set (Sym2 (Fin n)))ᶜ} := by
      ext t
      constructor
      · rintro ⟨⟨G, hG, rfl⟩, hU⟩
        rw [hAdef] at hG
        exact ⟨hG, hU⟩
      · rintro ⟨hEt, hU⟩
        refine ⟨⟨SimpleGraph.fromEdgeSet t, ?_, ?_⟩, hU⟩
        · rw [hAdef]
          show (E s : Set (Sym2 (Fin n))) ⊆ (SimpleGraph.fromEdgeSet t).edgeSet
          rw [SimpleGraph.edgeSet_fromEdgeSet]
          exact fun e he => ⟨hEt he, hU (hEt he)⟩
        · rw [SimpleGraph.edgeSet_fromEdgeSet]
          ext e
          exact ⟨fun h => h.1, fun h => ⟨h, hU h⟩⟩
    have hpi : (fun f : Sym2 (Fin n) → Prop => {i | f i}) ⁻¹'
        {t : Set (Sym2 (Fin n)) | (E s : Set (Sym2 (Fin n))) ⊆ t} =
        Set.pi (E s : Set (Sym2 (Fin n))) (fun _ => {True}) :=
      Set.ext fun f => ⟨fun h e he => eq_true (h he), fun h e he => of_eq_true (h e he)⟩
    rw [SimpleGraph.binomialRandom_apply', setBernoulli_apply_eq_apply_subsets, hset,
      ← setBernoulli_apply_eq_apply_subsets, setBernoulli_apply', hpi,
      Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
    rw [Finset.prod_congr rfl (g := fun _ => (toNNReal p : ENNReal)) ?_, Finset.prod_const]
    intro e he
    have h' := hEdiag s e he
    simp [h']
  have hreal : ∀ (p : I) s,
      (SimpleGraph.binomialRandom (Fin n) p).real (A s) = (p : ℝ) ^ (E s).card := by
    intro p s
    rw [measureReal_def, hμ, ENNReal.toReal_pow, ENNReal.coe_toReal, coe_toNNReal]
  have key : ∀ (G : SimpleGraph (Fin n)) (t : Finset (Finset (Fin n))),
      (∀ s, s ∈ t ↔ s ∈ Finset.powersetCard r Finset.univ ∧ G ∈ A s) →
      (t.card : ℝ) = ∑ s ∈ Finset.powersetCard r Finset.univ, (A s).indicator 1 G := by
    intro G t ht
    classical
    have ht' : t = (Finset.powersetCard r Finset.univ).filter (fun s => G ∈ A s) := by
      ext s
      rw [ht, Finset.mem_filter]
    rw [ht', Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    by_cases h : G ∈ A s <;> simp [h]
  have hC : (n.choose r : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hrn).ne'
  have hexp : ∀ p : I, OMA.S_mo_275935.expectedDensity n r p = (p : ℝ) ^ r.choose 2 := by
    intro p
    have hcd : ∀ G : SimpleGraph (Fin n), OMA.S_mo_275935.cliqueDensity r G =
        (∑ s ∈ Finset.powersetCard r Finset.univ, (A s).indicator 1 G) / (n.choose r : ℝ) := by
      intro G
      unfold OMA.S_mo_275935.cliqueDensity
      congr 1
      refine key G _ (fun s => ?_)
      classical
      rw [SimpleGraph.mem_cliqueFinset_iff, SimpleGraph.isNClique_iff, Finset.mem_powersetCard,
        hA]
      exact ⟨fun h => ⟨⟨Finset.subset_univ _, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
    have hsum : ∀ s ∈ Finset.powersetCard r (Finset.univ : Finset (Fin n)),
        (SimpleGraph.binomialRandom (Fin n) p).real (A s) = (p : ℝ) ^ r.choose 2 := by
      intro s hs
      rw [hreal, hE, Sym2.card_image_offDiag, (Finset.mem_powersetCard.1 hs).2]
    unfold OMA.S_mo_275935.expectedDensity
    simp only [hcd]
    rw [integral_div, integral_finsetSum (f := fun s G => (A s).indicator (1 : SimpleGraph (Fin n) → ℝ) G) _
      (fun s _ => (integrable_const (1 : ℝ)).indicator (hmeas s))]
    rw [Finset.sum_congr rfl (fun s _ => integral_indicator_one (hmeas s))]
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ hC
  refine ⟨hexp, ?_⟩
  refine ((convexOn_pow (r.choose 2)).subset Set.Icc_subset_Ici_self (convex_Icc 0 1)).congr ?_
  intro x hx
  show x ^ r.choose 2 =
    (if h : x ∈ Set.Icc (0 : ℝ) 1 then OMA.S_mo_275935.expectedDensity n r ⟨x, h⟩ else 0)
  rw [dif_pos hx, hexp]
