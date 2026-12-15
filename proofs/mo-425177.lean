import OMAStatements.S_mo_425177
import Mathlib

/-!
Transport the adjunction across the two Serre pairings and use their
naturality to verify both composition laws. Change the second coordinate
by an alternating sign. Multiplication by epsilon shifts the first
coordinate into the second.
-/

open CategoryTheory TrivSqZeroExt DualNumber in
theorem OMA.solution : type_of% @OMA.S_mo_425177.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro k _ C D _ _ _ _ _ _ F G adj S T P Q p₁ p₂ q₁ q₂ add sm ha hs
    let L := S.functor ⋙ G ⋙ T.inverse
    let U := S.functor ⋙ G
    let e (Y : D) (A : C) : (Y ⟶ G.obj A) ≃ₗ[k] (F.obj Y ⟶ A) :=
      { (adj.homEquiv Y A).symm with
        map_add' := ha Y A
        map_smul' := hs Y A }
    let b (Y Z : D) : (Y ⟶ T.functor.obj (T.inverse.obj Z)) ≃ₗ[k] (Y ⟶ Z) :=
      { toFun := fun f => f ≫ T.counit.app Z
        invFun := fun f => f ≫ T.counitInv.app Z
        left_inv := by intro f; simp
        right_inv := by intro f; simp
        map_add' := add _
        map_smul' := sm _ }
    let E (A : C) (Y : D) : (L.obj A ⟶ Y) ≃ (A ⟶ F.obj Y) :=
      ((Q (L.obj A) Y).trans
        ((((b Y (U.obj A)).trans (e Y (S.functor.obj A))).arrowCongr
          (LinearEquiv.refl k k)).trans (P A (F.obj Y)).symm)).toEquiv
    have pair (A : C) (Y : D) (h : L.obj A ⟶ Y) (z : F.obj Y ⟶ S.functor.obj A) :
        P A _ (E A Y h) z = Q (L.obj A) Y h
          (adj.homEquiv Y _ z ≫ T.counitInv.app (U.obj A)) := by
      dsimp only [E, LinearEquiv.coe_toEquiv, LinearEquiv.trans_apply]
      rw [LinearEquiv.apply_symm_apply]
      rfl
    have left {A' A : C} {Y : D} (a : A' ⟶ A) (h : L.obj A ⟶ Y) :
        E A' Y (L.map a ≫ h) = a ≫ E A Y h := by
      apply (P A' _).injective
      apply LinearMap.ext
      intro z
      rw [pair, p₁, pair, q₁, adj.homEquiv_naturality_right, Category.assoc, Category.assoc]
      exact congrArg (fun w => Q (L.obj A) Y h (adj.homEquiv Y _ z ≫ w))
        (T.counitInv_naturality (U.map a))
    refine ⟨Adjunction.mkOfHomEquiv (F := L) (G := F) ⟨E, ?_, ?_⟩⟩
    · intro A' A Y a h
      apply (E A' Y).injective
      rw [Equiv.apply_symm_apply, left, Equiv.apply_symm_apply]
    · intro A Y Y' h g
      apply (P A _).injective
      apply LinearMap.ext
      intro z
      rw [pair, p₂, pair, q₂, adj.homEquiv_naturality_left, Category.assoc]
  · intro R _ f hf
    refine ⟨fun a b h => sub_eq_zero.mp (hf _ (by rw [mul_sub, h, sub_self])), ?_, ?_⟩
    · intro M _ _ d hd
      refine ⟨fun n => (LinearEquiv.refl R (M n)).prodCongr
        (if n % 2 = 0 then LinearEquiv.neg R else LinearEquiv.refl R (M (n+1))), ?_⟩
      intro n x
      by_cases h : n % 2 = 0
      · have h' : (n+1) % 2 ≠ 0 := by omega
        simp [h, h', hd, sub_eq_add_neg]
      · have h' : (n+1) % 2 = 0 := by omega
        simp [h, h', hd, sub_eq_add_neg]
    · intro M N _ _ _ _ hn
      let K := LinearMap.ker (f • (LinearMap.id : M →ₗ[R] M))
      have mem (g : N →ₗ[R] M) (x : N) : g x ∈ K := by
        change f • g x = 0
        rw [← map_smul, hn, map_zero]
      exact ⟨{ toFun := fun g => g.codRestrict K (mem g)
               invFun := fun g => K.subtype.comp g
               left_inv := fun _ => rfl
               right_inv := fun _ => rfl
               map_add' := fun _ _ => rfl
               map_smul' := fun _ _ => rfl }⟩
  · intro k _ _
    let π := fstHom k k k
    have eq (x : DualNumber k) : eps * x = inr (fst x) := by
      apply TrivSqZeroExt.ext
      · simp
      · rw [DualNumber.snd_mul]
        simp
    have range (x : DualNumber k) : π x = 0 ↔ ∃ y : DualNumber k, eps * y = x := by
      constructor
      · intro h
        change fst x = 0 at h
        exact ⟨inl (snd x), by rw [eq]; ext <;> simp [h]⟩
      · rintro ⟨y, rfl⟩
        rw [map_mul, show π eps = 0 from rfl, zero_mul]
    refine ⟨⟨?_, eps_mul_eps⟩, ?_, ⟨range, fun x => ⟨inl x, rfl⟩⟩, ?_, ?_, ?_⟩
    · intro h
      exact one_ne_zero (show (1 : k) = 0 from congrArg snd h)
    · intro x
      rw [← range, eq]
      change inr (fst x) = (0 : DualNumber k) ↔ fst x = 0
      exact ⟨fun h => congrArg snd h, fun h => by rw [h]; rfl⟩
    · exact ⟨1, zero_mul _, fun ⟨y, h⟩ => zero_ne_one ((zero_mul y).symm.trans h)⟩
    · intro φ h x
      rw [h]
      exact zero_mul _
    · exact ⟨π, map_mul π, by rw [map_one]; exact one_ne_zero⟩
