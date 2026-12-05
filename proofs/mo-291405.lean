import OMAStatements.S_mo_291405
import Mathlib

/-!
Signed permutations commute with `flip`, so `g (i, true)` is the flip of `g (i, false)` and the
stabilizer condition only has to be checked on the atoms `(i, false)`. The equivariant bijection
is the orbit-stabilizer bijection, once the orbit of the reference labelling is identified with
the tabloids: translates of the reference are tabloids (the induced map on rows is a bijection),
and a tabloid is reached by the signed permutation built from a fiberwise bijection of rows.
-/

open OMA.S_mo_291405 in
theorem OMA.solution : type_of% @OMA.S_mo_291405.main := by
  intro n k row signed H
  have hcomm : ∀ (g : SignedPerm n) (a : Atom n), g.val (flip n a) = flip n (g.val a) := by
    intro g a
    have := Subgroup.mem_centralizer_iff.mp g.2 (flip n) (Set.mem_singleton _)
    exact (congrArg (fun p : Equiv.Perm (Atom n) => p a) this).symm
  have htrue : ∀ (g : SignedPerm n) (i : Fin n),
      g.val (i, true) = ((g.val (i, false)).1, !(g.val (i, false)).2) :=
    fun g i => hcomm g (i, false)
  refine ⟨fun g => ?_, ?_⟩
  · rw [MulAction.mem_stabilizer_iff]
    constructor
    · intro hg i
      have := congrFun hg (g.val (i, false))
      change reference row signed (g.val.symm (g.val (i, false))) = _ at this
      rw [Equiv.symm_apply_apply] at this
      simp only [reference, Prod.mk.injEq] at this
      obtain ⟨h1, h2⟩ := this
      refine ⟨h1.symm, fun hs => ?_⟩
      rw [← h1, hs, if_pos rfl, if_pos rfl] at h2
      exact h2.symm
    · intro hcond
      have hall : ∀ b, reference row signed (g.val b) = reference row signed b := by
        rintro ⟨i, b⟩
        obtain ⟨h1, h2⟩ := hcond i
        cases b
        · simp only [reference, h1]
          cases hs : signed (row i)
          · simp
          · simp [h2 hs]
        · rw [htrue]
          simp only [reference, h1]
          cases hs : signed (row i)
          · simp
          · simp [h2 hs]
      funext a
      change reference row signed (g.val.symm a) = reference row signed a
      have := hall (g.val.symm a)
      rw [Equiv.apply_symm_apply] at this
      exact this.symm
  · have hfwd : ∀ h : SignedPerm n,
        IsTabloid row signed (fun a => reference row signed (h.val a)) := by
      intro h
      refine ⟨fun i => ?_, fun j => ?_⟩
      · beta_reduce
        rw [htrue]
        generalize h.val (i, false) = p
        obtain ⟨m, c⟩ := p
        simp only [reference]
        cases signed (row m) <;> simp
      · have hinj : Function.Injective (fun i : Fin n => (h.val (i, false)).1) := by
          intro i i' hii
          by_cases hb : (h.val (i, false)).2 = (h.val (i', false)).2
          · exact congrArg Prod.fst (h.val.injective (Prod.ext hii hb))
          · have hne : h.val (i, true) = h.val (i', false) := by
              rw [htrue]
              refine Prod.ext hii ?_
              revert hb
              cases (h.val (i, false)).2 <;> cases (h.val (i', false)).2 <;> simp
            exact absurd (congrArg Prod.snd (h.val.injective hne)) (by simp)
        refine Finset.card_bijective _ (Finite.injective_iff_bijective.mp hinj) fun i => ?_
        simp [reference]
    have horbit : ∀ t, t ∈ MulAction.orbit (SignedPerm n) (reference row signed) ↔
        IsTabloid row signed t := by
      intro t
      constructor
      · rintro ⟨g, rfl⟩
        exact hfwd g⁻¹
      · intro htab
        have hfib : ∀ c, {a // row a = c} ≃ {b // (t (b, false)).1 = c} := fun c =>
          Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype, htab.2 c])
        obtain ⟨σ, hσ⟩ : ∃ σ : Fin n ≃ Fin n, ∀ i, (t (σ i, false)).1 = row i :=
          ⟨Equiv.ofFiberEquiv hfib, Equiv.ofFiberEquiv_map hfib⟩
        obtain ⟨g0, hg0⟩ : ∃ g0 : Equiv.Perm (Atom n), ∀ i b, g0 (i, b) =
            (σ i, xor b (if signed (row i) then (t (σ i, false)).2 else false)) :=
          ⟨⟨fun a => (σ a.1, xor a.2 (if signed (row a.1) then (t (σ a.1, false)).2 else false)),
            fun a => (σ.symm a.1, xor a.2
              (if signed (row (σ.symm a.1)) then (t (σ (σ.symm a.1), false)).2 else false)),
            fun a => by
              obtain ⟨i, b⟩ := a
              simp only [Equiv.symm_apply_apply]
              cases b <;> cases (if signed (row i) then (t (σ i, false)).2 else false) <;> rfl,
            fun a => by
              obtain ⟨i, b⟩ := a
              simp only [Equiv.apply_symm_apply]
              cases b <;> cases (if signed (row (σ.symm i)) then (t (i, false)).2 else false) <;>
                rfl⟩, fun _ _ => rfl⟩
        have hmem : g0 ∈ SignedPerm n := by
          refine Subgroup.mem_centralizer_iff.mpr fun f hf => ?_
          rw [Set.mem_singleton_iff] at hf
          subst hf
          ext1 a
          obtain ⟨i, b⟩ := a
          change flip n (g0 (i, b)) = g0 (i, !b)
          rw [hg0, hg0]
          refine Prod.ext rfl ?_
          cases b <;> cases (if signed (row i) then (t (σ i, false)).2 else false) <;> rfl
        have ht : ∀ a, t (g0 a) = reference row signed a := by
          rintro ⟨i, b⟩
          obtain ⟨h1, h2⟩ := htab.1 (σ i)
          have hσi := hσ i
          rw [hσi] at h2
          rw [hg0]
          simp only [reference]
          cases b <;> cases hs : signed (row i) <;> cases hc : (t (σ i, false)).2 <;>
            simp_all [Prod.ext_iff]
        refine ⟨⟨g0, hmem⟩, ?_⟩
        funext a
        change reference row signed (g0.symm a) = t a
        rw [← ht, Equiv.apply_symm_apply]
    refine ⟨(MulAction.orbitEquivQuotientStabilizer (SignedPerm n)
      (reference row signed)).symm.trans (Equiv.subtypeEquivRight horbit), fun g q => ?_⟩
    induction q using QuotientGroup.induction_on with
    | H h => exact mul_smul g h (reference row signed)
