import OMAStatements.S_mo_64490
import Mathlib

/-!
Take the group `G = Multiplicative (ZMod 2)` as a one-object category. Every morphism is invertible,
so a sieve on the object contains either no morphism or all of them. By naturality, a natural
transformation `s` from the representable presheaf to the presheaf of sieves sends `k` to the pullback
of `s (𝟙)` along `k`, so `s (k ≫ g) = s k` for the non-identity element `g`. Hence `s` cannot separate
the identity of the representable presheaf from `yoneda.map g`.
-/

open CategoryTheory Opposite in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_64490.main) := by
  intro h
  have hg0 : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ (1 : Multiplicative (ZMod 2)) := by decide
  let g0 : SingleObj.star (Multiplicative (ZMod 2)) ⟶ SingleObj.star (Multiplicative (ZMod 2)) :=
    Multiplicative.ofAdd (1 : ZMod 2)
  have hne : 𝟙 (yoneda.obj (SingleObj.star (Multiplicative (ZMod 2)))) ≠ yoneda.map g0 :=
    fun e => hg0 (yoneda.map_injective (((yoneda.map_id _).trans e).symm))
  obtain ⟨s, hs⟩ := h (SingleObj (Multiplicative (ZMod 2))) _ _ _ _ hne
  have key : ∀ (S : Sieve (SingleObj.star (Multiplicative (ZMod 2))))
      (V : SingleObj (Multiplicative (ZMod 2)))
      (a b : V ⟶ SingleObj.star (Multiplicative (ZMod 2))), S a → S b := by
    intro S V a b ha
    have := S.downward_closed ha (b ≫ Groupoid.inv a)
    rwa [Category.assoc, Groupoid.inv_comp, Category.comp_id] at this
  have nat : ∀ (U : (SingleObj (Multiplicative (ZMod 2)))ᵒᵖ)
      (k : U.unop ⟶ SingleObj.star (Multiplicative (ZMod 2))),
      s.app U k =
        Sieve.pullback k (s.app (op (SingleObj.star (Multiplicative (ZMod 2)))) (𝟙 _)) := by
    intro U k
    have h1 := NatTrans.naturality_apply s k.op (𝟙 (SingleObj.star (Multiplicative (ZMod 2))))
    have h2 : s.app U k = s.app U (k ≫ 𝟙 _) := by rw [Category.comp_id]
    exact h2.trans h1
  apply hs
  rw [Category.id_comp]
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro k
  rw [NatTrans.comp_app_apply]
  exact (nat U k).trans ((Sieve.ext fun V f => ⟨key _ V (f ≫ k) (f ≫ (k ≫ g0)),
    key _ V (f ≫ (k ≫ g0)) (f ≫ k)⟩).trans (nat U _).symm)
