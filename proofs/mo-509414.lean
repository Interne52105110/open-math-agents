import OMAStatements.S_mo_509414
import Mathlib

/-!
Dual projection yields a universal set. Removing that set from itself
contradicts transitive induction. The ordinary ZF sets model the base
theories, so the false sentence separates both extensions.
-/

open OMA.S_mo_509414 in
theorem OMA.solution : type_of% @OMA.S_mo_509414.main := by
  classical
  have bad (M : SmallSetStructure) (h : SmallAxioms M) (hi : TransitiveInduction M) : False := by
    let u := M.dualProject M.emptySet M.emptySet
    have hu (z) : M.mem z u := (h.dualProject _ _ |>.2 z).mpr fun _ e => e
    let y := M.pseudocomplement (M.singleton u) M.emptySet u
    have hy : ¬ M.mem u y := fun e => (h.emptySet.2 u).mp
      (((h.pseudocomplement _ _ _).2 u).mp e |>.1 ((h.singleton u).2 u |>.mpr rfl))
    apply hy
    refine hi u y (fun _ _ _ _ => hu _) ?_ u (hu u)
    intro z hz _
    refine ((h.pseudocomplement _ _ _).2 z).mpr ⟨?_, hu z⟩
    intro he
    obtain rfl := ((h.singleton u).2 z).mp he
    exact (hy (hz u (hu u))).elim
  let N : SetStructure := ⟨ZFSet.{0}, fun _ => False, fun a b => a ∈ b⟩
  have hn : IsZFA N := by
    refine ⟨⟨fun _ h => False.elim h, fun _ _ _ _ e => ZFSet.ext e,
      ⟨(∅ : ZFSet.{0}), id, ZFSet.notMem_empty⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · exact fun a b => ⟨({a, b} : ZFSet.{0}), id, fun _ => ZFSet.mem_pair⟩
    · exact fun a _ => ⟨ZFSet.sUnion a, id, fun _ => ZFSet.mem_sUnion⟩
    · intro a _
      refine ⟨ZFSet.powerset a, id, fun z => ZFSet.mem_powerset.trans ?_⟩
      exact ⟨fun e => ⟨id, fun _ hz => e hz⟩, fun e _ hz => e.2 _ hz⟩
    · refine ⟨ZFSet.omega, id, ⟨(∅ : ZFSet.{0}), ⟨id, ZFSet.notMem_empty⟩, ZFSet.omega_zero⟩, ?_⟩
      exact fun a e => ⟨insert a (a : ZFSet.{0}), ⟨id, fun _ =>
        ZFSet.mem_insert_iff.trans or_comm⟩, ZFSet.omega_succ e⟩
    · intro n φ v a _
      exact ⟨ZFSet.sep (fun z => N.realize φ (fun x => x.elim z v)) a, id, fun _ => ZFSet.mem_sep⟩
    · rintro a ⟨z,hz⟩
      obtain ⟨b,hb,he⟩ := ZFSet.regularity a (fun e => ZFSet.notMem_empty z (e ▸ (show z ∈ (a : ZFSet.{0}) from hz)))
      exact ⟨b,hb,fun w hw hwb => ZFSet.notMem_empty w (he ▸ (ZFSet.mem_inter.mpr ⟨hw,hwb⟩ : w ∈ (a : ZFSet.{0}) ∩ b))⟩
    · intro n φ v a _ h
      let f : ZFSet.{0} → ZFSet.{0} := fun x => if e : N.mem x a then (h x e).choose else ∅
      let _ : ZFSet.Definable₁ f := Classical.allZFSetDefinable (n := 1) (fun s => f (s 0))
      refine ⟨ZFSet.image f a, id, fun y => ZFSet.mem_image.trans ?_⟩
      apply exists_congr
      intro x
      apply and_congr_right
      intro hx
      rw [show f x = (h x hx).choose from dif_pos hx]
      exact ⟨fun e => e ▸ (h x hx).choose_spec.1, fun e => ((h x hx).choose_spec.2 y e).symm⟩
  constructor
  · intro hc
    exact hc ⊥ (fun M h => (bad M h.1 h.2).elim) N hn.toIsZermelo
  · intro _ hc
    exact hc ⊥ (fun M h => (bad M h.1 h.2.1).elim) N hn
