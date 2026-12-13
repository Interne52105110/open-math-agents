import OMAStatements.S_mo_356154
import Mathlib

/-!
Apply the direct product decomposition for normal Sylow subgroups to the multiplicative tag.
A Sylow subgroup in this abelian group consists exactly of elements killed by a prime power.
-/

theorem OMA.solution : type_of% @OMA.S_mo_356154.main := by
  intro G _ _
  classical
  let H := Multiplicative G
  let ps := (Nat.card H).primeFactors
  let P (p : ps) : Sylow p.val H := default
  have E : (∀ p : ps, ∀ Q : Sylow p.val H, Q) ≃* (∀ p : ps, P p) := by
    apply @MulEquiv.piCongrRight ps (fun p => ∀ Q : Sylow p.val H, Q) (fun p => P p) _ _
    intro p
    have := Fact.mk (Nat.prime_of_mem_primeFactors p.property)
    let _ := Sylow.unique_of_normal (P p) (by infer_instance)
    apply MulEquiv.piUnique
  let F := (Sylow.directProductOfNormal (G := H) (fun _ => by infer_instance)).symm.trans E
  have e (p : ps) : Additive (P p) ≃+ AddCommGroup.primaryComponent G p.val := by
    have hh (x : H) : x ∈ P p ↔ x.toAdd ∈ AddCommGroup.primaryComponent G p.val := by
      constructor
      · intro hx
        obtain ⟨k, hk⟩ := (P p).isPGroup' ⟨x, hx⟩
        exact ⟨k, congrArg (fun z : P p => z.val.toAdd) hk⟩
      · intro hx
        exact (CommGroup.primaryComponent.isPGroup (G := H) (p := p.val)).le_sylow_of_normal
          (P p) (show x ∈ CommGroup.primaryComponent H p.val from hx)
    exact {
      toFun := fun x => ⟨x.toMul.val.toAdd, (hh _).mp x.toMul.property⟩
      invFun := fun x => Additive.ofMul ⟨Multiplicative.ofAdd x.val, (hh _).mpr x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have eqv : Nonempty (G ≃+ ∀ p : (Nat.card H).primeFactors,
      AddCommGroup.primaryComponent G p.val) :=
    ⟨AddEquiv.toAdditive_toMultiplicative.symm.trans
      ((MulEquiv.toAdditive F).trans ((AddEquiv.piAdditive (fun p : ps => P p)).trans
        (AddEquiv.piCongrRight e)))⟩
  have he : Nat.card H = Fintype.card G := Nat.card_eq_fintype_card (α := G)
  rw [he] at eqv
  obtain ⟨u⟩ := eqv
  refine ⟨⟨u⟩, ?_⟩
  have h := Nat.card_congr u.toEquiv
  rw [Nat.card_pi, Nat.card_eq_fintype_card (α := G)] at h
  exact h.trans (Finset.prod_attach _ (fun p => Nat.card (AddCommGroup.primaryComponent G p)))
