import OMAStatements.S_mo_124326
import Mathlib

/-!
Intertwiners from the inflation of `ρ` to the permutation representation on `K × Fin 4` are
determined by their value at the point `(1, 0)`: the map `f ↦ (v ↦ f v (1, 0))` is a linear
equivalence onto the dual of `V`, with inverse `λ ↦ (v ↦ fun x => λ (ρ x.1⁻¹ v))`. Hence the
dimension equals `dim V`. The group-theoretic facts are checked by hand, and the permutation
facts on `Fin 4` by kernel computation.
-/

theorem OMA.solution : type_of% @OMA.S_mo_124326.main := by
  have key : ∀ (K : Type) [Group K] (V : Type) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ K V),
      Representation.IntertwiningMap (ρ.comp (MonoidHom.fst K (Equiv.Perm (Fin 4))))
        (OMA.S_mo_124326.permRep (OMA.S_mo_124326.action K)) ≃ₗ[ℂ] Module.Dual ℂ V := by
    intro K _ V _ _ ρ
    exact
      { toFun := fun f => (LinearMap.proj (((1 : K), (0 : Fin 4)) : K × Fin 4)) ∘ₗ f.toLinearMap
        map_add' := fun f g => LinearMap.ext fun v => rfl
        map_smul' := fun c f => LinearMap.ext fun v => rfl
        invFun := fun l => ⟨LinearMap.pi (fun x : K × Fin 4 => l ∘ₗ ρ x.1⁻¹), by
          intro g
          ext v x
          show l (ρ x.1⁻¹ (ρ g.1 v)) = l (ρ (g⁻¹.1 * x.1)⁻¹ v)
          rw [Prod.fst_inv, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]⟩
        left_inv := by
          intro f
          ext v x
          let g : K × Equiv.Perm (Fin 4) := (x.1⁻¹, Equiv.swap x.2 0)
          calc f (ρ x.1⁻¹ v) ((1 : K), (0 : Fin 4))
              = f ((ρ.comp (MonoidHom.fst K (Equiv.Perm (Fin 4)))) g v)
                  ((1 : K), (0 : Fin 4)) := rfl
            _ = f v (OMA.S_mo_124326.action K g⁻¹ ((1 : K), (0 : Fin 4))) :=
                congrFun (Representation.IntertwiningMap.isIntertwining _ _ f g v)
                  ((1 : K), (0 : Fin 4))
            _ = f v x := congrArg (f v) (by
                show (x.1⁻¹⁻¹ * 1, (Equiv.swap x.2 0)⁻¹ 0) = x
                rw [inv_inv, mul_one, Equiv.swap_inv, Equiv.swap_apply_right])
        right_inv := by
          intro l
          ext v
          show l (ρ (1 : K)⁻¹ v) = l v
          rw [inv_one, map_one, Module.End.one_apply] }
  have h1T : ∀ j : Fin 4, j ≠ 0 → ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ σ 1 = j := by
    decide +kernel
  have h2T : ∀ i j k l : Fin 4, i ≠ 0 → j ≠ 0 → k ≠ 0 → l ≠ 0 → i ≠ j → k ≠ l →
      ∃ σ : Equiv.Perm (Fin 4), σ 0 = 0 ∧ σ i = k ∧ σ j = l := by
    decide +kernel
  refine ⟨fun K _ _ => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro g h hgh
    have hx : ∀ i : Fin 4, (g.1 * 1, g.2 i) = (h.1 * 1, h.2 i) :=
      fun i => congrArg (fun e => e ((1 : K), i)) hgh
    exact Prod.ext (mul_right_cancel (congrArg Prod.fst (hx 0)))
      (Equiv.ext fun i => congrArg Prod.snd (hx i))
  · intro x y
    refine ⟨(y.1 * x.1⁻¹, Equiv.swap x.2 y.2), ?_⟩
    show (y.1 * x.1⁻¹ * x.1, Equiv.swap x.2 y.2 x.2) = y
    rw [inv_mul_cancel_right, Equiv.swap_apply_left]
  · have hne : ∀ i j : Fin 4, i ≠ j → ((1 : K), i) ≠ ((1 : K), j) :=
      fun i j hij h => hij (congrArg Prod.snd h)
    refine ⟨((1 : K), 0), ((1 : K), 1), {x | x.1 = 1 ∧ x.2 ≠ 0}, hne 1 0 (by decide),
      ⟨rfl, (by decide : (1 : Fin 4) ≠ 0)⟩, ?_,
      ⟨((1 : K), 2), ⟨rfl, (by decide : (2 : Fin 4) ≠ 0)⟩, ((1 : K), 3),
        ⟨rfl, (by decide : (3 : Fin 4) ≠ 0)⟩, hne 2 3 (by decide), hne 2 1 (by decide), hne 3 1 (by decide)⟩, ?_⟩
    · rintro ⟨a, j⟩
      constructor
      · rintro ⟨rfl, hj⟩
        obtain ⟨σ, h0, h1⟩ := h1T j hj
        refine ⟨((1 : K), σ), ?_, ?_⟩
        · show ((1 : K) * 1, σ 0) = ((1 : K), 0)
          rw [mul_one, h0]
        · show ((1 : K) * 1, σ 1) = ((1 : K), j)
          rw [mul_one, h1]
      · rintro ⟨g, hg1, hg2⟩
        have e1 : (g.1 * 1, g.2 0) = ((1 : K), (0 : Fin 4)) := hg1
        have e2 : (g.1 * 1, g.2 1) = (a, j) := hg2
        obtain ⟨h11, h12⟩ := Prod.mk.inj e1
        obtain ⟨h21, h22⟩ := Prod.mk.inj e2
        refine ⟨h21.symm.trans h11, ?_⟩
        intro hj
        subst hj
        exact absurd (g.2.injective (h22.trans h12.symm)) (by decide)
    · rintro ⟨a, i⟩ ⟨rfl, hi⟩ ⟨b, j⟩ ⟨rfl, hj⟩ ⟨c, k⟩ ⟨rfl, hk⟩ ⟨d, l⟩ ⟨rfl, hl⟩ hxy hxy'
      have hij : i ≠ j := fun h => hxy (by rw [h])
      have hkl : k ≠ l := fun h => hxy' (by rw [h])
      obtain ⟨σ, h0, hσi, hσj⟩ := h2T i j k l hi hj hk hl hij hkl
      refine ⟨((1 : K), σ), ?_, ?_, ?_⟩
      · show ((1 : K) * 1, σ 0) = ((1 : K), 0)
        rw [mul_one, h0]
      · show ((1 : K) * 1, σ i) = ((1 : K), k)
        rw [mul_one, hσi]
      · show ((1 : K) * 1, σ j) = ((1 : K), l)
        rw [mul_one, hσj]
  · intro V _ _ _ ρ
    exact (key K V ρ).finrank_eq.trans Subspace.dual_finrank_eq
  · intro χ
    refine ⟨?_, ⟨((-1 : ℤˣ), 1), fun h => ?_⟩, Module.finrank_self ℂ,
      ((key ℤˣ ℂ OMA.S_mo_124326.signLine).finrank_eq.trans Subspace.dual_finrank_eq).trans
        (Module.finrank_self ℂ)⟩
    · refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun a => ?_ }
      · exact bot_ne_top (α := Submodule ℂ ℂ)
          (congrArg Subrepresentation.toSubmodule h)
      · rcases eq_bot_or_eq_top a.toSubmodule with h | h
        · exact Or.inl (Subrepresentation.ext h)
        · exact Or.inr (Subrepresentation.ext h)
    · have h1 := LinearMap.congr_fun h (1 : ℂ)
      change ((((-1 : ℤˣ) : ℤ) : ℂ) • (1 : ℂ)) = 1 at h1
      norm_num at h1
