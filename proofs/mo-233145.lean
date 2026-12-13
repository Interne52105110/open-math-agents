import OMAStatements.S_mo_233145
import Mathlib

/-!
Over the field of two elements, the stabilizer of the symmetric cross tensor contains
a swap and a shear, so its plane is simple. An invariant complement to the fixed line
would also contain its generator by adding a pure tensor to its swap.
-/

open OMA.S_mo_233145 TensorProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233145.main) := by
  classical
  intro h
  let K := ZMod 2
  let V := K × K
  let e : V := (1, 0)
  let f : V := (0, 1)
  let X := TensorProduct K V V
  let t : X := e ⊗ₜ[K] f + f ⊗ₜ[K] e
  have two (x : X) : x + x = 0 := by
    rw [← two_smul K, show (2 : K) = 0 by decide, zero_smul]
  have ht : t ≠ 0 := by
    let B : V →ₗ[K] V →ₗ[K] K :=
      { toFun := fun x => x.1 • LinearMap.snd K K K
        map_add' := fun x y => add_smul x.1 y.1 (LinearMap.snd K K K)
        map_smul' := fun a x => mul_smul a x.1 (LinearMap.snd K K K) }
    intro hz
    have hh := congrArg (TensorProduct.lift B) hz
    rw [show t = e ⊗ₜ[K] f + f ⊗ₜ[K] e from rfl, map_add, map_zero] at hh
    change (1 : K) * 1 + 0 * 0 = 0 at hh
    simp at hh
  let H := (V →ₗ[K] V)ˣ
  let R : H →* (V →ₗ[K] V) := Units.coeHom _
  let D := tensorRep K H V V R R
  let G : Subgroup H :=
    { carrier := {g | D g t = t}
      one_mem' := by change D 1 t = t; rw [map_one]; rfl
      mul_mem' := by
        intro a b ha hb
        change D (a * b) t = t
        rw [map_mul, Module.End.mul_apply, show D b t = t from hb]
        exact ha
      inv_mem' := by
        intro a ha
        change D a⁻¹ t = t
        calc
          _ = D a⁻¹ (D a t) := congrArg (D a⁻¹) (show D a t = t from ha).symm
          _ = t := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]; rfl }
  let ρ := R.comp G.subtype
  let S : V →ₗ[K] V :=
    { toFun := fun x => (x.2, x.1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let A : V →ₗ[K] V :=
    { toFun := fun x => (x.1 + x.2, x.2)
      map_add' := fun x y => Prod.ext (add_add_add_comm _ _ _ _) rfl
      map_smul' := fun a x => Prod.ext (mul_add a x.1 x.2).symm rfl }
  have aa : A * A = 1 := by
    apply LinearMap.ext
    intro x
    change ((x.1 + x.2) + x.2, x.2) = x
    rw [add_assoc, ← two_smul K, show (2 : K) = 0 by decide, zero_smul, add_zero]
  let s : G := ⟨⟨S, S, rfl, rfl⟩, by
    change TensorProduct.map S S t = t
    rw [show t = e ⊗ₜ[K] f + f ⊗ₜ[K] e from rfl, map_add]
    exact add_comm (f ⊗ₜ[K] e) (e ⊗ₜ[K] f)⟩
  let a : G := ⟨⟨A, A, aa, aa⟩, by
    change TensorProduct.map A A t = t
    unfold t
    rw [map_add, map_tmul, map_tmul, show A e = e by simp [A, e],
      show A f = e + f by
        change ((0 : K) + 1, (1 : K)) = (1 + 0, 0 + 1)
        simp, tmul_add, add_tmul, add_add_add_comm, two, zero_add]⟩
  have simple : IsSimpleRep K G V ρ := by
    refine ⟨inferInstance, ?_⟩
    intro W hw
    by_cases hW : W = ⊥
    · exact Or.inl hW
    right
    have aux (x : V) (hx : x ∈ W) (hn : x.2 ≠ 0) : e ∈ W := by
      have hy : A x - x ∈ W := W.sub_mem (hw a x hx) hx
      have eq : x.2⁻¹ • (A x - x) = e := by
        change (x.2⁻¹ * (x.1 + x.2 - x.1), x.2⁻¹ * (x.2 - x.2)) = (1, 0)
        rw [add_sub_cancel_left, inv_mul_cancel₀ hn, sub_self, mul_zero]
      exact eq ▸ W.smul_mem x.2⁻¹ hy
    obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have he : e ∈ W := by
      by_cases h2 : x.2 = 0
      · exact aux (S x) (hw s x hx) (fun h1 => hn (Prod.ext h1 h2))
      · exact aux x hx h2
    have hf : f ∈ W := hw s e he
    apply eq_top_iff.mpr
    intro y _
    have eq : y.1 • e + y.2 • f = y := by
      change (y.1 * 1 + y.2 * 0, y.1 * 0 + y.2 * 1) = y
      simp
    exact eq ▸ W.add_mem (W.smul_mem y.1 he) (W.smul_mem y.2 hf)
  have fin : Finite G := by
    apply Finite.of_injective (fun g : G => (fun x : V => ρ g x))
    intro g g' heq
    apply Subtype.ext
    apply Units.ext
    apply LinearMap.ext
    exact congrFun heq
  let _ : Fintype G := Fintype.ofFinite G
  let W := Submodule.span K ({t} : Set X)
  let P := tensorRep K G V V ρ ρ
  have fixed (g : G) (x : X) (hx : x ∈ W) : P g x = x := by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, show P g t = t from g.property]
  obtain ⟨U, hu, hc⟩ := h K G V ρ simple W (fun g x hx => (fixed g x hx).symm ▸ hx)
  have hm : e ⊗ₜ[K] f ∈ W ⊔ U := by rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨w, hw, u, hU, heq⟩ := Submodule.mem_sup.mp hm
  have htU : t ∈ U := by
    have eq : t = u + P s u := by
      calc
        t = e ⊗ₜ[K] f + P s (e ⊗ₜ[K] f) := rfl
        _ = _ := by rw [← heq, map_add, fixed s w hw, add_add_add_comm, two, zero_add]
    rw [eq]
    exact U.add_mem hU (hu s u hU)
  exact ht (Submodule.disjoint_def.mp hc.disjoint t (Submodule.mem_span_singleton_self t) htU)
