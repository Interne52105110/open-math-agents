import OMAStatements.S_mse_380216
import Mathlib

/-!
Conjugate a contraction of E by the group coordinate in each chart,
scaling time by a cutoff supported in the chart. Compose these operations
over a finite cover. At time one the result forgets the initial value.
-/

open OMA.S_mse_380216 Set Filter Topology in
open unitInterval in
theorem OMA.solution : type_of% @OMA.S_mse_380216.main := by
  classical
  intro G B P E _ _ _ _ _ _ _ _ _ _ _ _ _ π h
  obtain ⟨y, ⟨H⟩⟩ := id_nullhomotopic E
  have H0 (z : E) : H (0,z) = z := H.map_zero_left z
  have H1 (z : E) : H (1,z) = y := H.map_one_left z
  let Good (U : Set B) := ∃ F : C(I × P × E, E),
    (∀ p z, F (0,p,z) = z) ∧
    (∀ (t : I) (p : P) (z : E) (g : G), F (t,g • p,g • z) = g • F (t,p,z)) ∧
    ∀ p : P, π p ∈ U → ∀ z w, F (1,p,z) = F (1,p,w)
  have localGood (b : B) : ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ Good U := by
    obtain ⟨e,hb,he⟩ := h.charts b
    obtain ⟨U,hu,hbu,hus,huc⟩ := exists_open_between_and_isCompact_closure
      isCompact_singleton e.open_baseSet (singleton_subset_iff.mpr hb)
    obtain ⟨f,hf,_,hs,hr⟩ :=
      exists_continuousMap_one_of_isCompact_subset_isOpen huc e.open_baseSet hus
    let a : C(B,I) := ⟨fun x => ⟨f x,hr x⟩, f.continuous.subtype_mk _⟩
    let k (p : P) := (e p).2
    let F (x : I × P × E) := k x.2.1 •
      H (x.1 * a (π x.2.1), (k x.2.1)⁻¹ • x.2.2)
    have off (t : I) (p : P) (z : E) (hp : π p ∉ tsupport f) :
        F (t,p,z) = z := by
      have ha : a (π p) = 0 := by
        apply Subtype.ext
        change f (π p) = 0
        by_contra hn
        exact hp (subset_closure (show π p ∈ Function.support f from hn))
      simp [F,ha,H0]
    have hc : Continuous F := by
      apply continuous_iff_continuousAt.mpr
      intro x
      by_cases hx : π x.2.1 ∈ e.baseSet
      · have hk : ContinuousAt (fun u : I × P × E => k u.2.1) x :=
          (e.toOpenPartialHomeomorph.continuousAt (e.mem_source.mpr hx)).snd.comp (f := fun u : I × P × E => u.2.1)
            continuous_snd.fst.continuousAt
        have ha : Continuous (fun u : I × P × E => a (π u.2.1)) :=
          a.continuous.comp (h.continuous_proj.comp continuous_snd.fst)
        exact hk.smul (H.continuous.continuousAt.comp
          ((continuous_fst.continuousAt.mul ha.continuousAt).prodMk
            (hk.inv.smul continuous_snd.snd.continuousAt)))
      · have hn : ∀ᶠ u : I × P × E in 𝓝 x, π u.2.1 ∉ tsupport f :=
          (h.continuous_proj.comp continuous_snd.fst).continuousAt
            ((isClosed_tsupport f).isOpen_compl.mem_nhds (mt (@hs _) hx))
        apply (continuous_snd.snd : Continuous (fun u : I × P × E => u.2.2)).continuousAt.congr
        filter_upwards [hn] with u hu'
        exact (off _ _ _ hu').symm
    refine ⟨U,hu,hbu (mem_singleton b),⟨F,hc⟩,?_,?_,?_⟩
    · intro p z
      change F (0,p,z) = z
      simp [F,H0]
    · intro t p z g
      change F (t,g • p,g • z) = g • F (t,p,z)
      by_cases hp : π p ∈ e.baseSet
      · have hk : k (g • p) = g * k p := he g p (e.mem_source.mpr hp)
        simp [F,hk,h.invariant,mul_smul, mul_inv_rev]
      · have hn : π p ∉ tsupport f := mt (@hs _) hp
        rw [off t (g • p) (g • z) (by rwa [h.invariant]), off t p z hn]
    · intro p hp z w
      have ha : a (π p) = 1 := Subtype.ext (hf (subset_closure hp))
      change F (1,p,z) = F (1,p,w)
      simp [F,ha,H1]
  choose U ho hm hg using localGood
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun b _ => mem_iUnion.mpr ⟨b,hm b⟩)
  have combine (r : Finset B) : Good (⋃ b ∈ r, U b) := by
    induction r using Finset.induction_on with
    | empty =>
      exact ⟨⟨fun x => x.2.2,continuous_snd.snd⟩,fun _ _ => rfl,fun _ _ _ _ => rfl,
        fun p hp => by simp at hp⟩
    | @insert b r _ ih =>
      obtain ⟨F,f0,fe,f1⟩ := hg b
      obtain ⟨D,d0,de,d1⟩ := ih
      refine ⟨⟨fun x => F (x.1,x.2.1,D x), F.continuous.comp
        (continuous_fst.prodMk (continuous_snd.fst.prodMk D.continuous))⟩,?_,?_,?_⟩
      · intro p z
        exact (f0 _ _).trans (d0 p z)
      · intro t p z g
        change F (t,g • p,D (t,g • p,g • z)) = g • F (t,p,D (t,p,z))
        rw [de,fe]
      · intro p hp z w
        change F (1,p,D (1,p,z)) = F (1,p,D (1,p,w))
        rw [Finset.set_biUnion_insert] at hp
        rcases hp with hb | hr
        · exact f1 p hb _ _
        · rw [d1 p hr z w]
  obtain ⟨F,f0,fe,f1⟩ := combine s
  have endpt (p : P) := f1 p (hs (mem_univ _))
  let c : (EquivariantMaps G P E) := ⟨⟨fun p => F (1,p,y), by fun_prop⟩, by
    intro g p
    exact (endpt (g • p) y (g • y)).trans (fe 1 p y g)⟩
  let A (x : I × (EquivariantMaps G P E)) : (EquivariantMaps G P E) := ⟨⟨fun p => F (x.1,p,x.2.val p), by fun_prop⟩, by
    intro g p
    change F (x.1,g • p,x.2.val (g • p)) = g • F (x.1,p,x.2.val p)
    rw [x.2.property,fe]⟩
  apply (contractible_iff_id_nullhomotopic (EquivariantMaps G P E)).mpr
  refine ⟨c,⟨⟨⟨A,?_⟩,?_,?_⟩⟩⟩
  · apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun x : (I × (EquivariantMaps G P E)) × P => F (x.1.1,x.2,x.1.2.val x.2))
    fun_prop
  · intro f
    exact Subtype.ext (ContinuousMap.ext fun p => f0 p (f.val p))
  · intro f
    exact Subtype.ext (ContinuousMap.ext fun p => endpt p (f.val p) y)
