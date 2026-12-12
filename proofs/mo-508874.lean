import OMAStatements.S_mo_508874
import Mathlib

/-!
Parts 1 and 2 are formal consequences of the axioms: we derive the additive group facts
(cancellation, `mul a 0 = 0`, homomorphisms preserve `0` and negation, the pairing is
biadditive so it kills `0` and commutes with negation). The projection formula and the
invertibility of the degree factor show that coarse triviality of `pi_* a` is the same as
the vanishing of the pairing against pulled back classes. Quotient maps are built with
`Quot.lift`. For Part 3 we take every module to be `F_3` itself, the pairing to be the
multiplication, and either the identity pullback (coincidence) or the zero pullback with a
zero coarse degree (failure); the finitely many identities in `F_3` are checked by `decide`.
-/

open OMA.S_mo_508874 in
theorem OMA.solution : type_of% @OMA.S_mo_508874.main := by
  have Kaz : ∀ (K : CRing) (a : K.carrier), K.add a K.zero = a := fun K a => by
    rw [K.add_comm]; exact K.zero_add a
  have Kan : ∀ (K : CRing) (a : K.carrier), K.add a (K.neg a) = K.zero := fun K a => by
    rw [K.add_comm]; exact K.add_left_neg a
  have Kcan : ∀ (K : CRing) (a b c : K.carrier), K.add a b = K.add a c → b = c := by
    intro K a b c h
    calc b = K.add (K.add (K.neg a) a) b := by rw [K.add_left_neg, K.zero_add]
      _ = K.add (K.neg a) (K.add a b) := K.add_assoc _ _ _
      _ = K.add (K.neg a) (K.add a c) := by rw [h]
      _ = K.add (K.add (K.neg a) a) c := (K.add_assoc _ _ _).symm
      _ = c := by rw [K.add_left_neg, K.zero_add]
  have Kmz : ∀ (K : CRing) (a : K.carrier), K.mul a K.zero = K.zero := by
    intro K a
    apply Kcan K (K.mul a K.zero)
    rw [← K.left_distrib, K.zero_add, Kaz]
  have Ksub : ∀ (K : CRing) (a b : K.carrier), K.add a (K.neg b) = K.zero → a = b := by
    intro K a b h
    calc a = K.add a (K.add (K.neg b) b) := by rw [K.add_left_neg, Kaz]
      _ = K.add (K.add a (K.neg b)) b := (K.add_assoc _ _ _).symm
      _ = b := by rw [h, K.zero_add]
  have Maz : ∀ {K : CRing} (M : KMod K) (a : M.carrier), M.add a M.zero = a := fun M a => by
    rw [M.add_comm]; exact M.zero_add a
  have Man : ∀ {K : CRing} (M : KMod K) (a : M.carrier), M.add a (M.neg a) = M.zero :=
    fun M a => by rw [M.add_comm]; exact M.add_left_neg a
  have Mcan : ∀ {K : CRing} (M : KMod K) (a b c : M.carrier), M.add a b = M.add a c → b = c := by
    intro K M a b c h
    calc b = M.add (M.add (M.neg a) a) b := by rw [M.add_left_neg, M.zero_add]
      _ = M.add (M.neg a) (M.add a b) := M.add_assoc _ _ _
      _ = M.add (M.neg a) (M.add a c) := by rw [h]
      _ = M.add (M.add (M.neg a) a) c := (M.add_assoc _ _ _).symm
      _ = c := by rw [M.add_left_neg, M.zero_add]
  have Mnz : ∀ {K : CRing} (M : KMod K), M.neg M.zero = M.zero := by
    intro K M
    have h := Man M M.zero
    rwa [M.zero_add] at h
  have Hz : ∀ {K : CRing} {M N : KMod K} (f : KModHom M N), f.fn M.zero = N.zero := by
    intro K M N f
    apply Mcan N (f.fn M.zero)
    rw [← f.map_add, M.zero_add, Maz]
  have Hneg : ∀ {K : CRing} {M N : KMod K} (f : KModHom M N) (x : M.carrier),
      f.fn (M.neg x) = N.neg (f.fn x) := by
    intro K M N f x
    apply Mcan N (f.fn x)
    rw [← f.map_add, Man, Man, Hz]
  have IRz : ∀ {K : CRing} (D : DMCoarseChowData K) (α : D.A_stack_k.carrier),
      D.interDeg α D.A_stack_c.zero = K.zero := by
    intro K D α
    apply Kcan K (D.interDeg α D.A_stack_c.zero)
    rw [← D.interDeg_add_right, D.A_stack_c.zero_add, Kaz]
  have ILz : ∀ {K : CRing} (D : DMCoarseChowData K) (β : D.A_stack_c.carrier),
      D.interDeg D.A_stack_k.zero β = K.zero := by
    intro K D β
    apply Kcan K (D.interDeg D.A_stack_k.zero β)
    rw [← D.interDeg_add_left, D.A_stack_k.zero_add, Kaz]
  have IRn : ∀ {K : CRing} (D : DMCoarseChowData K) α β,
      D.interDeg α (D.A_stack_c.neg β) = K.neg (D.interDeg α β) := by
    intro K D α β
    apply Kcan K (D.interDeg α β)
    rw [← D.interDeg_add_right, Man, IRz, Kan]
  have ILn : ∀ {K : CRing} (D : DMCoarseChowData K) α β,
      D.interDeg (D.A_stack_k.neg α) β = K.neg (D.interDeg α β) := by
    intro K D α β
    apply Kcan K (D.interDeg α β)
    rw [← D.interDeg_add_left, Man, ILz, Kan]
  have hSR : ∀ {K : CRing} (D : DMCoarseChowData K) α1 α2, StackNumRel D α1 α2 →
      ∀ β, D.interDeg α1 β = D.interDeg α2 β := by
    intro K D α1 α2 h β
    have h1 := h β
    rw [D.interDeg_add_left, ILn] at h1
    exact Ksub K _ _ h1
  have hRS : ∀ {K : CRing} (D : DMCoarseChowData K) α1 α2,
      (∀ β, D.interDeg α1 β = D.interDeg α2 β) → StackNumRel D α1 α2 := by
    intro K D α1 α2 h β
    show D.interDeg (D.A_stack_k.add α1 (D.A_stack_k.neg α2)) β = K.zero
    rw [D.interDeg_add_left, ILn, h β, Kan]
  have hCR : ∀ {K : CRing} (D : DMCoarseChowData K) β1 β2, CompNumRel D β1 β2 →
      ∀ α, D.interDeg α β1 = D.interDeg α β2 := by
    intro K D β1 β2 h α
    have h1 := h α
    rw [D.interDeg_add_right, IRn] at h1
    exact Ksub K _ _ h1
  have hRC : ∀ {K : CRing} (D : DMCoarseChowData K) β1 β2,
      (∀ α, D.interDeg α β1 = D.interDeg α β2) → CompNumRel D β1 β2 := by
    intro K D β1 β2 h α
    show D.interDeg α (D.A_stack_c.add β1 (D.A_stack_c.neg β2)) = K.zero
    rw [D.interDeg_add_right, IRn, h α, Kan]
  have hCT : ∀ {K : CRing} (D : DMCoarseChowData K) α,
      IsCoarseNumTriv D (D.piPush.toHom.fn α) ↔ ∀ c, D.interDeg α (D.piPull.fn c) = K.zero := by
    intro K D α
    constructor
    · intro h c
      have h1 := h c
      rw [D.proj_formula] at h1
      calc D.interDeg α (D.piPull.fn c)
          = K.mul K.one (D.interDeg α (D.piPull.fn c)) := (K.one_mul _).symm
        _ = K.mul (K.mul D.degFactorInv D.degFactor) (D.interDeg α (D.piPull.fn c)) := by
          rw [D.degFactor_inv]
        _ = K.mul D.degFactorInv (K.mul D.degFactor (D.interDeg α (D.piPull.fn c))) :=
          K.mul_assoc _ _ _
        _ = K.zero := by rw [h1, Kmz]
    · intro h c
      show D.opDeg c (D.piPush.toHom.fn α) = K.zero
      rw [D.proj_formula, h c, Kmz]
  have part2a : ∀ {K : CRing} (D : DMCoarseChowData K),
      (∀ α, IsCoarseNumTriv D (D.piPush.toHom.fn α) → IsStackNumTriv D α) →
      ∃ pairOp : NOp D → NIntComp D → K.carrier,
        ∀ α β, pairOp (Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α))
          (Quot.mk (CompNumRel D) β) = D.interDeg α β := by
    intro K D H
    refine ⟨fun x y => Quot.lift (fun a => Quot.lift (fun β => D.interDeg (D.piPush.invHom.fn a) β)
        (fun β1 β2 h => hCR D β1 β2 h _) y) ?_ x, fun α β => ?_⟩
    · intro a1 a2 h
      have hc : IsCoarseNumTriv D (D.piPush.toHom.fn (D.A_stack_k.add (D.piPush.invHom.fn a1)
          (D.A_stack_k.neg (D.piPush.invHom.fn a2)))) := by
        rw [D.piPush.toHom.map_add, Hneg, D.piPush.right_inv, D.piPush.right_inv]
        exact h
      induction y using Quot.ind with
      | mk β => exact hSR D _ _ (H _ hc) β
    · show D.interDeg (D.piPush.invHom.fn (D.piPush.toHom.fn α)) β = D.interDeg α β
      rw [D.piPush.left_inv]
  have R1 : ∀ a b c : Fin 3, Fin.val (f3Ring.mul (f3Ring.add a b) c) =
      Fin.val (f3Ring.add (f3Ring.mul a c) (f3Ring.mul b c)) := by decide
  have R2 : ∀ a r b : Fin 3, Fin.val (f3Ring.mul a (f3Ring.mul r b)) =
      Fin.val (f3Ring.mul r (f3Ring.mul a b)) := by decide
  have R5 : ∀ a : Fin 3, Fin.val (f3Ring.mul f3Ring.one (f3Ring.mul a f3Ring.zero)) =
      Fin.val f3Ring.zero := by decide
  have R6 : Fin.val (f3Ring.mul f3Ring.one f3Ring.one) ≠ Fin.val f3Ring.zero := by decide
  have R8 : ∀ c x1 x2 : Fin 3,
      Fin.val (f3Ring.mul f3Ring.one (f3Ring.mul (f3Ring.add x1 x2) c)) =
      Fin.val (f3Ring.add (f3Ring.mul f3Ring.one (f3Ring.mul x1 c))
        (f3Ring.mul f3Ring.one (f3Ring.mul x2 c))) := by decide
  have R9 : ∀ a : Fin 3, Fin.val (f3Ring.mul a f3Ring.one) = a.val := by decide
  have R10 : Fin.val (f3Ring.mul f3Ring.zero f3Ring.one) ≠
      Fin.val (f3Ring.mul f3Ring.one f3Ring.one) := by decide
  have Z1 : ∀ r : Fin 3, Fin.val (f3Ring.mul r f3Ring.zero) = Fin.val f3Ring.zero := by decide
  have Z2 : Fin.val (f3Ring.add f3Ring.zero f3Ring.zero) = Fin.val f3Ring.zero := by decide
  let M3 : KMod f3Ring :=
    { carrier := Fin 3, zero := f3Ring.zero, add := f3Ring.add, neg := f3Ring.neg,
      smul := f3Ring.mul,
      add_assoc := f3Ring.add_assoc, add_comm := f3Ring.add_comm, zero_add := f3Ring.zero_add,
      add_left_neg := f3Ring.add_left_neg, one_smul := f3Ring.one_mul,
      mul_smul := f3Ring.mul_assoc, smul_add := f3Ring.left_distrib,
      add_smul := fun r s x => Fin.ext (R1 r s x) }
  let I3 : KModHom M3 M3 :=
    { fn := fun x => x, map_add := fun _ _ => rfl, map_smul := fun _ _ => rfl }
  let Iso3 : KModIso M3 M3 :=
    { toHom := I3, invHom := I3, left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let Z3 : KModHom M3 M3 :=
    { fn := fun _ => f3Ring.zero, map_add := fun _ _ => (Fin.ext Z2).symm,
      map_smul := fun r _ => (Fin.ext (Z1 r)).symm }
  let D3a : DMCoarseChowData f3Ring :=
    { A_stack_k := M3, A_stack_c := M3, A_coarse_k := M3, Op_coarse_k := M3,
      piPush := Iso3, piPull := I3, interDeg := f3Ring.mul,
      interDeg_add_left := fun a1 a2 b => Fin.ext (R1 a1 a2 b),
      interDeg_add_right := f3Ring.left_distrib,
      interDeg_smul_left := f3Ring.mul_assoc,
      interDeg_smul_right := fun r a b => Fin.ext (R2 a r b),
      opDeg := fun c x => f3Ring.mul f3Ring.one (f3Ring.mul x c),
      opDeg_add_right := fun c x1 x2 => Fin.ext (R8 c x1 x2),
      degFactor := f3Ring.one, degFactorInv := f3Ring.one,
      degFactor_inv := f3Ring.one_mul f3Ring.one,
      proj_formula := fun _ _ => rfl }
  let D3b : DMCoarseChowData f3Ring :=
    { A_stack_k := M3, A_stack_c := M3, A_coarse_k := M3, Op_coarse_k := M3,
      piPush := Iso3, piPull := Z3, interDeg := f3Ring.mul,
      interDeg_add_left := fun a1 a2 b => Fin.ext (R1 a1 a2 b),
      interDeg_add_right := f3Ring.left_distrib,
      interDeg_smul_left := f3Ring.mul_assoc,
      interDeg_smul_right := fun r a b => Fin.ext (R2 a r b),
      opDeg := fun _ _ => f3Ring.zero,
      opDeg_add_right := fun _ _ _ => (Fin.ext Z2).symm,
      degFactor := f3Ring.one, degFactorInv := f3Ring.one,
      degFactor_inv := f3Ring.one_mul f3Ring.one,
      proj_formula := fun _ α => (Fin.ext (R5 α)).symm }
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K D
    have h1a : ∀ α, IsStackNumTriv D α → IsCoarseNumTriv D (D.piPush.toHom.fn α) :=
      fun α h => (hCT D α).mpr (fun _ => h _)
    refine ⟨h1a, ⟨Quot.lift (fun α => Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α)) ?_,
      fun α => rfl, ?_⟩,
      ⟨fun x y => Quot.lift (fun α => Quot.lift (fun β => D.interDeg α β)
        (fun β1 β2 h => hCR D β1 β2 h α) y) ?_ x, fun α β => rfl, ?_, ?_⟩⟩
    · intro α1 α2 h
      apply Quot.sound
      have e : D.piPush.toHom.fn (D.A_stack_k.add α1 (D.A_stack_k.neg α2)) =
          D.A_coarse_k.add (D.piPush.toHom.fn α1) (D.A_coarse_k.neg (D.piPush.toHom.fn α2)) := by
        rw [D.piPush.toHom.map_add, Hneg]
      show IsCoarseNumTriv D
        (D.A_coarse_k.add (D.piPush.toHom.fn α1) (D.A_coarse_k.neg (D.piPush.toHom.fn α2)))
      rw [← e]
      exact h1a _ h
    · intro y
      induction y using Quot.ind with
      | mk x =>
        refine ⟨Quot.mk _ (D.piPush.invHom.fn x), ?_⟩
        show Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn (D.piPush.invHom.fn x)) = Quot.mk _ x
        rw [D.piPush.right_inv]
    · intro α1 α2 h
      induction y using Quot.ind with
      | mk β => exact hSR D α1 α2 h β
    · intro x1 x2 h
      induction x1 using Quot.ind with
      | mk α1 =>
        induction x2 using Quot.ind with
        | mk α2 =>
          apply Quot.sound
          exact hRS D α1 α2 (fun β => h (Quot.mk _ β))
    · intro y1 y2 h
      induction y1 using Quot.ind with
      | mk β1 =>
        induction y2 using Quot.ind with
        | mk β2 =>
          apply Quot.sound
          exact hRC D β1 β2 (fun α => h (Quot.mk _ α))
  · intro K D
    refine ⟨⟨fun H => part2a D H, fun H => ?_⟩,
      ⟨fun H α h => H α ((hCT D α).mpr h), fun H α h => H α ((hCT D α).mp h)⟩,
      fun hs α h β => ?_⟩
    · obtain ⟨P, hP⟩ := H
      intro α h β
      have e : Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn α) =
          Quot.mk (CoarseNumRel D) (D.piPush.toHom.fn D.A_stack_k.zero) := by
        apply Quot.sound
        show IsCoarseNumTriv D (D.A_coarse_k.add (D.piPush.toHom.fn α)
          (D.A_coarse_k.neg (D.piPush.toHom.fn D.A_stack_k.zero)))
        rw [Hz, Mnz, Maz]
        exact h
      rw [← hP α β, e, hP, ILz]
    · obtain ⟨c, rfl⟩ := hs β
      exact (hCT D α).mp h c
  · obtain ⟨P, hP⟩ := part2a D3a (fun α h => (hCT D3a α).mp h)
    refine ⟨D3a, fun α => hCT D3a α, P, hP, ?_, Quot.mk _ f3Ring.one, Quot.mk _ f3Ring.one, ?_⟩
    · intro x1 x2 h
      induction x1 using Quot.ind with
      | mk a1 =>
        induction x2 using Quot.ind with
        | mk a2 =>
          have e1 : D3a.interDeg a1 f3Ring.one = D3a.interDeg a2 f3Ring.one :=
            ((hP a1 f3Ring.one).symm.trans (h (Quot.mk _ f3Ring.one))).trans (hP a2 f3Ring.one)
          have e2 : a1 = a2 := Fin.ext ((R9 a1).symm.trans ((congrArg Fin.val e1).trans (R9 a2)))
          rw [e2]
    · intro h0
      have e := (hP f3Ring.one f3Ring.one).symm.trans h0
      exact R6 (congrArg Fin.val e)
  · refine ⟨D3b, ⟨f3Ring.one, fun _ => rfl, fun h => R6 (congrArg Fin.val (h f3Ring.one))⟩, ?_⟩
    rintro ⟨P, hP⟩
    have e : Quot.mk (CoarseNumRel D3b) (D3b.piPush.toHom.fn f3Ring.one) =
        Quot.mk (CoarseNumRel D3b) (D3b.piPush.toHom.fn f3Ring.zero) :=
      Quot.sound (fun _ => rfl)
    have h1 := hP f3Ring.one f3Ring.one
    rw [e] at h1
    exact R10 (congrArg Fin.val ((hP f3Ring.zero f3Ring.one).symm.trans h1))
