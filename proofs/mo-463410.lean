import OMAStatements.S_mo_463410
import Mathlib

/-!
Use the index formula for images and compare both relative indices of the intersection.
Restrictions of binary sequences give unbounded finite indices.
-/

open OMA.S_mo_463410 in
theorem OMA.solution : type_of% @OMA.S_mo_463410.main := by
  refine ⟨?_,?_,?_,?_⟩
  · intro G _ Q _ π ρ H h hn m hm
    have hd := H.index_map_dvd (h.1 m hm)
    exact ⟨hd,Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd⟩
  · intro G _ Q _ π ρ H M h hM m hm hdiv
    have eq := h.2 m M hM.1 hm hdiv
    have hk : (π m).ker ≤ H := by
      intro x hx
      apply hM.2
      rw [MonoidHom.mem_ker, ← eq, MonoidHom.mem_ker.mp hx, map_one]
    refine ⟨H.index_map_eq (h.1 m hm) hk, ?_⟩
    ext x
    obtain ⟨y,rfl⟩ := h.1 m hm x
    rw [Subgroup.mem_comap, eq]
    change y ∈ (H.map (π m)).comap (π m) ↔ y ∈ (H.map (π M)).comap (π M)
    rw [Subgroup.comap_map_eq,Subgroup.comap_map_eq,sup_of_le_left hk,sup_of_le_left hM.2]
  · intro N _ C H hc hn
    have : C.Normal := Subgroup.normal_of_index_eq_two hc
    have hd := Subgroup.relIndex_dvd_index_of_normal C H
    rw [hc] at hd
    have he := (Nat.dvd_prime Nat.prime_two).mp hd
    have e := he.resolve_left (mt Subgroup.relIndex_eq_one.mp hn)
    have h1 := Subgroup.relIndex_mul_index (show C ⊓ H ≤ H from inf_le_right)
    have h2 := Subgroup.relIndex_mul_index (show C ⊓ H ≤ C from inf_le_left)
    rw [Subgroup.inf_relIndex_right,e] at h1
    rw [Subgroup.inf_relIndex_left,hc] at h2
    change H.index = H.relIndex C
    omega
  · let K := Multiplicative (ZMod 2)
    let π (m : ℕ) : (ℕ → K) →* (Fin m → K) :=
      { toFun := fun x i => x i.val
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    let ρ (m d : ℕ) (_ : d ∣ m) : (Fin m → K) →* (Fin d → K) :=
      if h : d ≤ m then
        { toFun := fun x i => x (Fin.castLE h i)
          map_one' := rfl
          map_mul' := fun _ _ => rfl }
      else 1
    refine ⟨ℕ → K, inferInstance, fun m => Fin m → K, fun _ => inferInstance,
      π,ρ,⊥,⟨?_,?_⟩,?_⟩
    · intro m _ x
      refine ⟨fun i => if h : i < m then x ⟨i,h⟩ else 1, ?_⟩
      funext i
      change (if h : i.val < m then x ⟨i.val,h⟩ else 1) = x i
      rw [dif_pos i.isLt]
    · intro m d _ hm h g
      unfold ρ
      rw [dif_pos (Nat.le_of_dvd hm h)]
      rfl
    · intro B
      refine ⟨B+1,by omega,?_⟩
      rw [Subgroup.map_bot,Subgroup.index_bot,Nat.card_fun,Nat.card_fin]
      have hk : Nat.card K = 2 := by
        change Nat.card (ZMod 2) = 2
        rw [Nat.card_eq_fintype_card,ZMod.card]
      rw [hk]
      exact lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
