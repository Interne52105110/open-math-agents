import OMAStatements.S_mo_416366
import Mathlib

/-!
Every object is a homotopy colimit of finite objects (density), so it suffices to show `P` holds for
finite objects. `P` is closed under retracts: if `A` is a retract of `B`, the telescope of the
idempotent `r ≫ i` on `B` satisfies `P` and is isomorphic to `A` by the Whitehead theorem.
A finite `A` is a retract of `S ∨ A`, so `D(S) ∧ A` is a retract of `D(S ∨ A) ∧ (S ∨ A)`,
and `D(S) ∧ A ≅ A`.
-/

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_416366.main := by
  intro C _ S P hiso hsm hcolim
  have hret : ∀ {A B : C}, Retract A B → P B → P A := by
    intro A B h hB
    obtain ⟨e, he⟩ : ∃ e : B ⟶ B, e = h.r ≫ h.i := ⟨_, rfl⟩
    have hPcol : P (S.hcol (S.tel e)) :=
      hcolim _ fun k => by
        obtain ⟨φ⟩ := S.stages e k
        exact hiso φ.symm hB
    have her : e ≫ h.r = h.r := by
      rw [he, Category.assoc, h.retract, Category.comp_id]
    obtain ⟨f, hf⟩ := S.lift e h.r her
    have hie : h.i ≫ e = h.i := by
      rw [he, ← Category.assoc, h.retract, Category.id_comp]
    have G : ∀ k, h.i ≫ S.inc e k = h.i ≫ S.inc e 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        calc h.i ≫ S.inc e (k+1) = (h.i ≫ e) ≫ S.inc e (k+1) := by rw [hie]
          _ = h.i ≫ S.inc e k := by rw [Category.assoc, S.step]
          _ = h.i ≫ S.inc e 0 := ih
    have hcomp : ∀ k, S.inc e k ≫ f ≫ h.i ≫ S.inc e 0 = S.inc e k := by
      intro k
      rw [← Category.assoc, hf k, ← G (k+1), ← Category.assoc, ← he, S.step]
    have Y : ∀ n y, (S.piS n).map (h.i ≫ S.inc e 0) ((S.piS n).map f y) = y := by
      intro n y
      obtain ⟨k, a, rfl⟩ := S.represented e n y
      conv_rhs => rw [← hcomp k]
      simp only [Functor.map_comp_apply]
    have hbij : ∀ n, Function.Bijective ((S.piS n).map f) := by
      intro n
      refine ⟨fun y y' hyy' => by rw [← Y n y, hyy', Y n y'],
        fun x => ⟨(S.piS n).map (h.i ≫ S.inc e 0) x, ?_⟩⟩
      rw [← Functor.map_comp_apply, Category.assoc, hf 0, h.retract,
        Functor.map_id_apply]
    have : IsIso f := S.whitehead f hbij
    exact hiso (asIso f) hPcol
  have hfin : ∀ A, S.finite A → P A := by
    intro A hA
    have hPW := hsm _ (S.wedge_fin S.sphere_fin hA)
    obtain ⟨Li, Lr, hL⟩ := S.left S.sphere A
    obtain ⟨Ri, Rr, hR⟩ := S.right S.sphere A
    have huv : S.dual.map Lr.op ≫ S.dual.map Li.op = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, ← op_comp, hL, op_id, CategoryTheory.Functor.map_id]
    have hr : Retract ((S.smash.obj (S.dual.obj (Opposite.op S.sphere))).obj A)
        ((S.smash.obj (S.dual.obj (Opposite.op (S.wedge S.sphere A)))).obj
          (S.wedge S.sphere A)) :=
      ⟨(S.smash.map (S.dual.map Lr.op)).app A ≫ (S.smash.obj _).map Ri,
        (S.smash.map (S.dual.map Li.op)).app _ ≫ (S.smash.obj _).map Rr, by
          rw [Category.assoc, ← Category.assoc ((S.smash.obj _).map Ri), NatTrans.naturality,
            Category.assoc, ← Category.assoc ((S.smash.map _).app A), ← NatTrans.comp_app,
            ← CategoryTheory.Functor.map_comp, huv, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
            ← CategoryTheory.Functor.map_comp, hR, CategoryTheory.Functor.map_id]⟩
    exact hiso (S.unitIso A) (hret hr hPW)
  intro X
  obtain ⟨j, hj, ⟨φ⟩⟩ := S.density X
  exact hiso φ (hcolim j fun i => hfin _ (hj i))
