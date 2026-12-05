import OMAStatements.S_mo_419631
import Mathlib

/-!
Each subgroup `H` of index `m` gives the action of `G` on `G ⧸ H`; label the cosets by `Fin m`
with the coset `H` labelled `0`. The resulting homomorphism `G → Perm (Fin m)` is determined by
the images of the generators in `S`, and `H` is the stabiliser of `0`, so `H` is determined by
an element of `S → Perm (Fin m)`, a set of size `(m!)^|S|`. For the last claim, the subgroups
`φ^k(H)` for `k = 0, …, N` (with `N` the number of subgroups of index `m`) all have index `m`,
so two of them coincide by pigeonhole, and then `φ^(j-i)(H) = H`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_419631.main := by
  intro G _ S hS m hm
  let z : Fin m := ⟨0, hm⟩
  have hex : ∀ H : {H : Subgroup G | H.index = m},
      ∃ e : G ⧸ H.1 ≃ Fin m, e (QuotientGroup.mk 1) = z := by
    intro H
    have hH : H.1.index = m := H.2
    have hfin : Finite (G ⧸ H.1) := Nat.finite_of_card_ne_zero (by
      rw [← Subgroup.index, hH]; exact hm.ne')
    let e0 : G ⧸ H.1 ≃ Fin m := (Finite.equivFin (G ⧸ H.1)).trans (finCongr hH)
    exact ⟨e0.trans (Equiv.swap (e0 (QuotientGroup.mk 1)) z), by simp⟩
  choose e he using hex
  let ρ : ∀ H : {H : Subgroup G | H.index = m}, G →* Equiv.Perm (Fin m) := fun H =>
    (e H).permCongrHom.toMonoidHom.comp (MulAction.toPermHom G (G ⧸ H.1))
  have hρ : ∀ H g x, ρ H g x = e H (g • (e H).symm x) := fun _ _ _ => rfl
  have key : ∀ H g, g ∈ H.1 ↔ ρ H g z = z := by
    intro H g
    have hsymm : (e H).symm z = QuotientGroup.mk 1 := (Equiv.symm_apply_eq _).mpr (he H).symm
    rw [hρ, hsymm, ← he H, (e H).apply_eq_iff_eq, MulAction.Quotient.smul_mk, smul_eq_mul,
      mul_one, QuotientGroup.eq, mul_one, inv_mem_iff]
  let F : {H : Subgroup G | H.index = m} → (S → Equiv.Perm (Fin m)) := fun H s => ρ H s
  have hinj : Function.Injective F := by
    intro H K hHK
    have hρHK : ρ H = ρ K := MonoidHom.eq_of_eqOn_dense hS (fun x hx => congrFun hHK ⟨x, hx⟩)
    apply Subtype.ext
    ext g
    rw [key H g, key K g, hρHK]
  have hfinite : {H : Subgroup G | H.index = m}.Finite :=
    Set.finite_coe_iff.mp (Finite.of_injective F hinj)
  have hcard : {H : Subgroup G | H.index = m}.ncard ≤ (Nat.factorial m) ^ S.card := by
    rw [← Nat.card_coe_set_eq]
    refine (Nat.card_le_card_of_injective F hinj).trans (le_of_eq ?_)
    rw [Nat.card_fun, Nat.card_perm, Nat.card_eq_fintype_card (α := Fin m), Fintype.card_fin,
      Nat.card_eq_fintype_card (α := S), Fintype.card_coe]
  refine ⟨hfinite, hcard, ?_⟩
  intro H hH φ
  set N := {H : Subgroup G | H.index = m}.ncard with hN
  let f : ℕ → Subgroup G := fun k => H.map (φ ^ k).toMonoidHom
  have hmaps : ∀ k ∈ ((Finset.range (N + 1) : Finset ℕ) : Set ℕ),
      f k ∈ {H : Subgroup G | H.index = m} := by
    intro k _
    show (H.map (φ ^ k).toMonoidHom).index = m
    rw [← hH]
    exact Subgroup.index_map_equiv H (φ ^ k)
  have hlt : ({H : Subgroup G | H.index = m}).ncard <
      ((Finset.range (N + 1) : Finset ℕ) : Set ℕ).ncard := by
    rw [Set.ncard_coe_finset, Finset.card_range]
    omega
  obtain ⟨x, hx, y, hy, hxy, hfxy⟩ := Set.exists_ne_map_eq_of_ncard_lt_of_maps_to hlt hmaps hfinite
  have fin : ∀ i j, i < j → j ≤ N → f i = f j →
      ∃ n : ℕ, 0 < n ∧ n ≤ (Nat.factorial m) ^ S.card ∧ H.map (φ ^ n).toMonoidHom = H := by
    intro i j hij hjN hfij
    refine ⟨j - i, by omega, by omega, ?_⟩
    apply Subgroup.map_injective (f := (φ ^ i).toMonoidHom) (φ ^ i).injective
    have hcomp : (φ ^ i).toMonoidHom.comp (φ ^ (j - i)).toMonoidHom = (φ ^ j).toMonoidHom := by
      ext z
      show (φ ^ i) ((φ ^ (j - i)) z) = (φ ^ j) z
      rw [← MulAut.mul_apply, ← pow_add, Nat.add_sub_cancel' hij.le]
    rw [Subgroup.map_map, hcomp]
    exact hfij.symm
  have hx' : x ≤ N := by
    have := Finset.mem_range.mp (Finset.mem_coe.mp hx); omega
  have hy' : y ≤ N := by
    have := Finset.mem_range.mp (Finset.mem_coe.mp hy); omega
  rcases lt_or_gt_of_ne hxy with h | h
  · exact fin x y h hy' hfxy
  · exact fin y x h hx' hfxy.symm
