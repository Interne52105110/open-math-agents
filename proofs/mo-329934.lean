import OMAStatements.S_mo_329934
import Mathlib

/-!
An infimum of vector topologies is a vector topology, so both limit topologies are vector
topologies. For continuity of `g`, the topology induced by `g` from the limit topology on `W`
is a vector topology making every `j i` continuous (as `g ∘ j i = k i ∘ f i`), hence it is
coarser than the limit topology on `V`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_329934.main := by
  intro I E F V W _ _ _ _ _ _ _ _ _ _ j k f g h
  have hInfV : ∀ ts : Set (TopologicalSpace V), (∀ τ ∈ ts, OMA.S_mo_329934.VectorTopology τ) →
      OMA.S_mo_329934.VectorTopology (sInf ts) := fun ts hts =>
    And.intro (topologicalAddGroup_sInf fun τ hτ => And.left (hts τ hτ))
      (And.intro (continuousSMul_sInf fun τ hτ => And.left (And.right (hts τ hτ)))
        (LocallyConvexSpace.sInf fun τ hτ => And.right (And.right (hts τ hτ))))
  have hInfW : ∀ ts : Set (TopologicalSpace W), (∀ τ ∈ ts, OMA.S_mo_329934.VectorTopology τ) →
      OMA.S_mo_329934.VectorTopology (sInf ts) := fun ts hts =>
    And.intro (topologicalAddGroup_sInf fun τ hτ => And.left (hts τ hτ))
      (And.intro (continuousSMul_sInf fun τ hτ => And.left (And.right (hts τ hτ)))
        (LocallyConvexSpace.sInf fun τ hτ => And.right (And.right (hts τ hτ))))
  have hind : ∀ t : TopologicalSpace W, OMA.S_mo_329934.VectorTopology t →
      OMA.S_mo_329934.VectorTopology (t.induced g) := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := ht
    exact And.intro (topologicalAddGroup_induced g)
      (And.intro (continuousSMul_induced g) (LocallyConvexSpace.induced g))
  have hVj : OMA.S_mo_329934.VectorTopology (OMA.S_mo_329934.limitTopology j) :=
    hInfV _ fun _ hτ => And.left hτ
  have hVk : OMA.S_mo_329934.VectorTopology (OMA.S_mo_329934.limitTopology k) :=
    hInfW _ fun _ hτ => And.left hτ
  refine And.intro hVj (And.intro hVk ?_)
  refine continuous_iff_le_induced.mpr ?_
  refine sInf_le (And.intro (hind _ hVk) fun i => ?_)
  refine continuous_induced_rng.mpr ?_
  have hk : @Continuous (F i) W _ (OMA.S_mo_329934.limitTopology k) (k i) :=
    continuous_sInf_rng.mpr fun _ hτ => And.right hτ i
  have key : ∀ t : TopologicalSpace W, @Continuous (F i) W _ t (k i) →
      @Continuous (E i) W _ t (k i ∘ f i) := fun _ ht => ht.comp (f i).continuous
  have heq : (g ∘ j i) = (k i ∘ f i) := funext fun x => LinearMap.congr_fun (h i) x
  rw [heq]
  exact key _ hk
