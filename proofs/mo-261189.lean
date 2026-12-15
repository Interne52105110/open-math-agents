import OMAStatements.S_mo_261189
import Mathlib

/-!
The trace detects the kernel since finite order operators are semisimple
and their eigenvalues lie on the unit circle. For a proper nontrivial
normal subgroup take a minimal nonzero invariant subspace of the zero-sum
functions on the quotient, indexing the quotient by a finite ordinal.
-/

open Module Module.End Representation in
theorem OMA.solution : type_of% @OMA.S_mo_261189.main := by
  classical
  intro G _ _
  have detect (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V) (g : G) (ht : ρ.character g = ρ.character 1) :
      ρ g = 1 := by
    have hn : Fintype.card G ≠ 0 := Fintype.card_ne_zero
    have hp : ρ g ^ Fintype.card G = 1 := by
      rw [← map_pow, pow_card_eq_one, map_one]
    have hs : Module.End.IsSemisimple (ρ g) := by
      apply isSemisimple_of_squarefree_aeval_eq_zero
        (Polynomial.separable_X_pow_sub_C (1 : ℂ) (Nat.cast_ne_zero.mpr hn) one_ne_zero).squarefree
      simp [hp]
    have aux (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ = 1) :
        s.sum.re ≤ s.card ∧ (s.sum.re = s.card → ∀ z ∈ s, z = 1) := by
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons a s ih =>
        have ha := h a (Multiset.mem_cons_self _ _)
        obtain ⟨hl,he⟩ := ih (fun z hz => h z (Multiset.mem_cons_of_mem hz))
        have hr := (Complex.re_le_norm a).trans_eq ha
        simp only [Multiset.sum_cons, Complex.add_re, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one, Multiset.mem_cons]
        refine ⟨by linarith, fun e z hz => ?_⟩
        rcases hz with hz | hz
        · subst z
          apply Complex.ext
          · simp only [Complex.one_re]; linarith
          · have hh := Complex.normSq_eq_norm_sq a
            rw [Complex.normSq_apply, ha, show a.re = 1 by linarith] at hh
            simp only [Complex.one_im]
            nlinarith
        · exact he (by linarith) z hz
    have hsplit := IsAlgClosed.splits (ρ g).charpoly
    have he := aux (ρ g).charpoly.roots (by
      intro z hz
      have hv := (hasEigenvalue_iff_isRoot_charpoly (ρ g) z).mpr
        ((Polynomial.mem_roots (ρ g).charpoly_monic.ne_zero).mp hz)
      have hw := hv.pow (Fintype.card G)
      rw [hp] at hw
      obtain ⟨v,hv',hne⟩ := hw.exists_hasEigenvector
      rw [mem_eigenspace_iff] at hv'
      exact Complex.norm_eq_one_of_pow_eq_one (smul_left_injective ℂ hne
        (hv'.symm.trans (one_smul ℂ v).symm)) hn)
    have ht' : (ρ g).charpoly.roots.sum = (finrank ℂ V : ℂ) := by
      rw [← trace_eq_sum_roots_charpoly_of_splits hsplit, ← char_one ρ]
      exact ht
    have hall := he.2 (by rw [ht', Complex.natCast_re, hsplit.natDegree_eq_card_roots.symm,
      LinearMap.charpoly_natDegree])
    have htop : ⊤ ≤ Module.End.eigenspace (ρ g) 1 := by
      rw [← hs.iSup_eigenspace_eq_top]
      refine iSup_le fun z => ?_
      by_cases hz : Module.End.eigenspace (ρ g) z = ⊥
      · rw [hz]; exact bot_le
      have ez := hall z ((Polynomial.mem_roots (ρ g).charpoly_monic.ne_zero).mpr
        ((hasEigenvalue_iff_isRoot_charpoly (ρ g) z).mp hz))
      rw [ez]
    exact LinearMap.ext fun v => (mem_eigenspace_iff.mp
      (htop (Submodule.mem_top : v ∈ (⊤ : Submodule ℂ V)))).trans (one_smul ℂ v)
  constructor
  · intro hs
    refine ⟨inferInstance, ?_⟩
    intro V _ _ _ ρ hi g hc hg ht
    let K := ρ.ker
    rcases hs.eq_bot_or_eq_top_of_normal K inferInstance with h | h
    · have hmem : g ∈ K := detect V ρ g ht
      rw [h] at hmem
      exact hg hmem
    have hall (x : G) : ρ x = 1 := show x ∈ K by rw [h]; trivial
    have hn : (⊥ : Subrepresentation ρ) ≠ ⊤ := bot_ne_top
    have hn' : (⊤ : Submodule ℂ V) ≠ ⊥ :=
      fun e => hn (Subrepresentation.toSubmodule_injective e.symm)
    obtain ⟨v,_,hv⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn'
    let W : Subrepresentation ρ := ⟨Submodule.span ℂ {v}, by
      intro x w hw
      rw [hall]; exact hw⟩
    have hw : W ≠ ⊥ := by
      intro e
      have hv' : v ∈ W := Submodule.subset_span (by simp)
      rw [e] at hv'
      exact hv hv'
    have hw' : Submodule.span ℂ {v} = ⊤ :=
      congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top W).resolve_left hw)
    have hd := finrank_span_singleton hv (K := ℂ)
    rw [hw', finrank_top] at hd
    apply hc
    funext x
    rw [show ρ.character x = ρ.character 1 by unfold character; rw [hall, hall], char_one, hd,
      Nat.cast_one]
  rintro ⟨hnt,h⟩
  refine { toNontrivial := hnt, eq_bot_or_eq_top_of_normal := ?_ }
  intro N hN
  by_contra! hproper
  obtain ⟨g,hg,hne⟩ := show ∃ g ∈ N, g ≠ (1 : G) from by
    by_contra! hle
    exact hproper.1 (eq_bot_iff.mpr fun x hx => hle x hx)
  have vanish (n : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (hd : finrank ℂ V = n) (ρ : Representation ℂ G V) (hk : ρ g = 1)
      (hf : ∀ v, (∀ a, ρ a v = v) → v = 0) : ∀ v : V, v = 0 := by
    induction n using Nat.strong_induction_on generalizing V with
    | h n ih =>
      by_cases ht : (⊤ : Submodule ℂ V) = ⊥
      · intro v
        have hv : v ∈ (⊤ : Submodule ℂ V) := Submodule.mem_top
        rw [ht] at hv
        exact hv
      have hirr : IsIrreducible ρ := by
        apply isSimpleOrder_iff_isAtom_top.mpr
        refine ⟨fun e => ht (congrArg Subrepresentation.toSubmodule e), ?_⟩
        intro W hw
        have hl : W.toSubmodule < ⊤ := lt_top_iff_ne_top.mpr
          (fun e => hw.ne (Subrepresentation.toSubmodule_injective e))
        have hd' := Submodule.finrank_lt_finrank_of_lt hl
        rw [finrank_top, hd] at hd'
        have hv := ih _ hd' W.toSubmodule rfl W.toRepresentation (by
          apply LinearMap.ext
          intro v
          apply Subtype.ext
          change ρ g v.val = v.val
          rw [hk]; rfl) (by
          intro v hv
          exact Subtype.ext (hf _ fun a => congrArg Subtype.val (hv a)))
        apply Subrepresentation.toSubmodule_injective
        exact eq_bot_iff.mpr fun v hmem => congrArg Subtype.val (hv ⟨v,hmem⟩)
      have hc : ρ.character = fun _ => (1 : ℂ) := by
        by_contra hn
        apply h V ρ g hn hne
        unfold character
        rw [hk, map_one ρ]
      intro v
      apply hf
      intro a
      rw [detect V ρ a (by rw [hc])]
      rfl
  let Q := G ⧸ N
  let _ : Fintype Q := Fintype.ofFinite Q
  let I := Fin (Fintype.card Q)
  let e : Q ≃ I := Fintype.equivFin Q
  let π := QuotientGroup.mk' N
  let p (x : G) : Equiv.Perm I := e.symm.trans ((Equiv.mulLeft (π x)⁻¹).trans e)
  let ρ : Representation ℂ G (I → ℂ) :=
    { toFun := fun x => { toFun := fun f i => f (p x i),
                           map_add' := by intros; rfl,
                           map_smul' := by intros; rfl }
      map_one' := by apply LinearMap.ext; intro f; funext i; change f (p 1 i) = f i; simp [p]
      map_mul' := by
        intro a b
        apply LinearMap.ext
        intro f
        funext i
        change f (p (a*b) i) = f (p b (p a i))
        simp [p] }
  let W : Subrepresentation ρ :=
    { toSubmodule := LinearMap.ker (∑ i : I, LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ)
      apply_mem_toSubmodule := by
        intro x f hf
        simp only [LinearMap.mem_ker, LinearMap.sum_apply, LinearMap.proj_apply] at hf ⊢
        exact (Equiv.sum_comp (p x) f).trans hf }
  have hπ : π g = 1 := (QuotientGroup.eq_one_iff _).mpr hg
  have hz := vanish _ W.toSubmodule rfl W.toRepresentation (by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext i
    change v.val (p g i) = v.val i
    simp [p, hπ]) (by
    intro v hv
    have hc (i : I) : v.val i = v.val (e 1) := by
      obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective N (e.symm i)
      have he := congrFun (congrArg Subtype.val (hv x)) i
      change v.val (p x i) = v.val i at he
      simpa [p, show π x = e.symm i from hx] using he.symm
    have hsum : ∑ i, v.val i = 0 := by
      have hm := v.property
      change (∑ i : I, LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ) v.val = 0 at hm
      simpa only [LinearMap.sum_apply, LinearMap.proj_apply] using hm
    have : Nonempty I := ⟨e 1⟩
    rw [Finset.sum_congr (rfl : (Finset.univ : Finset I) = _) (fun i _ => hc i)] at hsum
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
    apply Subtype.ext
    funext i
    exact (hc i).trans ((mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)))
  obtain ⟨a,ha⟩ : ∃ a : G, a ∉ N := by
    by_contra! hn
    exact hproper.2 (eq_top_iff.mpr fun x _ => hn x)
  have he : e (π a) ≠ e 1 := fun hh => ha ((QuotientGroup.eq_one_iff _).mp (e.injective hh))
  let f : I → ℂ := fun i => (if i = e (π a) then 1 else 0) - (if i = e 1 then 1 else 0)
  have hf : f ∈ W.toSubmodule := by
    change (∑ i : I, LinearMap.proj i : (I → ℂ) →ₗ[ℂ] ℂ) f = 0
    have delta (j : I) : (∑ i : I, if i = j then (1 : ℂ) else 0) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        exact if_neg hij
      · simp
    simp only [LinearMap.sum_apply, LinearMap.proj_apply, f, Finset.sum_sub_distrib, delta, sub_self]
  have hh : f (e (π a)) = 0 := congrFun (congrArg Subtype.val (hz ⟨f,hf⟩)) _
  simp [f, he] at hh
