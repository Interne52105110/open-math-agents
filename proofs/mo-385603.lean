import OMAStatements.S_mo_385603
import Mathlib

/-!
Let X act by shifting the summands along the inclusions. Modulo the shift
each summand becomes a graded piece. Modulo shift minus identity every
finite sum can be moved into a single summand, where evaluation is injective.
-/

set_option maxHeartbeats 1000000 in
open OMA.S_mo_385603 DirectSum Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_385603.main := by
  classical
  intro R _ M _ _ F
  let V := fun i : ℤ => ↥(F.F i)
  let D := DirectSum ℤ V
  let L := lof R ℤ V
  let inc := fun i => Submodule.inclusion (F.mono i)
  let T : Module.End R D := toModule R ℤ D (fun i => (L (i+1)).comp (inc i))
  have shift (i) (x : V i) : T (L i x) = L (i+1) (inc i x) :=
    by unfold T L; rw [toModule_lof]; rfl
  let G := fun i => grPiece F i
  let B := DirectSum ℤ G
  let P := fun i : ℤ => (F.F i).comap (F.F (i+1)).subtype
  let J := lof R ℤ G
  let e := (Equiv.addRight (1 : ℤ)).symm
  let re : D ≃ₗ[R] DirectSum ℤ (fun i => V (i+1)) := lequivCongrLeft R e
  let g : D →ₗ[R] B := (toModule R ℤ B (M := fun i => V (i+1))
    (fun i => (J i).comp (P i).mkQ)).comp re.toLinearMap
  have gL (i : ℤ) (x : V (i+1)) : g (L (i+1) x) = J i ((P i).mkQ x) := by
    have eq : re (L (i+1) x) = lof R ℤ (fun j => V (j+1)) i x := by
      apply re.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      symm
      exact lequivCongrLeft_symm_lof R (h := e) (M := V) (k := i) (x := x)
    unfold g
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, eq, toModule_lof]
    rfl
  have gs : Function.Surjective g := by
    intro b
    induction b using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | of i x =>
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective (P i) x
      exact ⟨_, gL i y⟩
    | add x y hx hy =>
      obtain ⟨v, rfl⟩ := hx
      obtain ⟨w, rfl⟩ := hy
      exact ⟨_, map_add g v w⟩
  let U := LinearMap.range T
  have gker : U ≤ LinearMap.ker g := by
      rintro _ ⟨d, rfl⟩
      change g (T d) = 0
      induction d using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, zero_add]
      | of i x =>
        change g (T (L i x)) = 0
        rw [shift, gL]
        have h : (P i).mkQ (inc i x) = 0 := by
          rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
          exact x.property
        rw [h, map_zero]
  let f : D →ₗ[R] M := toModule R ℤ M (fun i => (F.F i).subtype)
  have fL (i) (x : V i) : f (L i x) = x.val := by unfold f L; rw [toModule_lof]; rfl
  have fs : Function.Surjective f := by
    intro x
    obtain ⟨i, hi⟩ := F.exhaustive x
    exact ⟨_, fL i ⟨x, hi⟩⟩
  let W := LinearMap.range (T - 1)
  have fker : W = LinearMap.ker f := by
    apply le_antisymm
    · rintro _ ⟨d, rfl⟩
      change f (T d - d) = 0
      rw [map_sub, sub_eq_zero]
      induction d using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
      | of i x =>
        change f (T (L i x)) = f (L i x)
        rw [shift, fL, fL]
        rfl
    · have move (i : ℤ) (x : V i) (j : ℤ) (h : i ≤ j) :
          ∃ y : V j, y.val = x.val ∧ W.mkQ (L j y) = W.mkQ (L i x) := by
        induction j, h using Int.leInduction with
        | base => exact ⟨x, rfl, rfl⟩
        | succ j _ ih =>
          obtain ⟨y, hy, he⟩ := ih
          refine ⟨inc j y, hy, ?_⟩
          rw [← he, ← shift, ← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
          exact ⟨L j y, rfl⟩
      have repr (d : D) : ∃ i, ∃ x : V i, f d = x.val ∧ W.mkQ d = W.mkQ (L i x) := by
        induction d using DirectSum.induction_on with
        | zero => exact ⟨0, 0, map_zero _, by rw [map_zero (L 0)]⟩
        | of i x => exact ⟨i, x, fL i x, rfl⟩
        | add v w hv hw =>
          obtain ⟨i, x, hx, ex⟩ := hv
          obtain ⟨j, y, hy, ey⟩ := hw
          obtain ⟨a, ha, ea⟩ := move i x (max i j) (le_max_left ..)
          obtain ⟨b, hb, eb⟩ := move j y (max i j) (le_max_right ..)
          refine ⟨_, a+b, ?_, ?_⟩
          · rw [map_add, hx, hy, ← ha, ← hb]
            rfl
          · rw [map_add, ex, ey, ← ea, ← eb, map_add, map_add]
      intro d hd
      obtain ⟨i, x, hx, he⟩ := repr d
      have hz : x = 0 := Subtype.ext (hx.symm.trans (LinearMap.mem_ker.mp hd))
      rw [← W.ker_mkQ, LinearMap.mem_ker, he, hz, map_zero, map_zero]
  have fib0 : Nonempty ((D ⧸ U) ≃ₗ[R] B) := by
    have h (i : ℤ) : P i ≤ LinearMap.ker (U.mkQ.comp (L (i+1))) := by
      intro x hx
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact ⟨_, shift i ⟨x.val, hx⟩⟩
    let w : B →ₗ[R] D ⧸ U := toModule R ℤ _ (M := G)
      (fun i => (P i).liftQ _ (h i))
    have inv (d : D) : w (g d) = U.mkQ d := by
      induction d using DirectSum.induction_on with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
      | of i x =>
        obtain ⟨j, rfl⟩ : ∃ j : ℤ, i = j + 1 := ⟨i-1, by omega⟩
        change w (g (L (j+1) x)) = _
        rw [gL]
        unfold w J
        rw [toModule_lof]
        rfl
    refine ⟨(LinearEquiv.ofBijective w ⟨?_, ?_⟩).symm⟩
    · intro a b hab
      obtain ⟨x, rfl⟩ := gs a
      obtain ⟨y, rfl⟩ := gs b
      rw [inv, inv] at hab
      have hz : x - y ∈ U := (Submodule.Quotient.eq U).mp hab
      have he : g (x-y) = 0 := LinearMap.mem_ker.mp (gker hz)
      calc
        g x = g (x-y+y) := by rw [sub_add_cancel]
        _ = g y := by rw [map_add, he, zero_add]
    · intro b
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective U b
      exact ⟨g x, inv x⟩
  have fib1 : Nonempty ((D ⧸ W) ≃ₗ[R] M) := by
    let q : D ⧸ W →ₗ[R] M := W.liftQ f fker.le
    have qmk (x : D) : q (Submodule.Quotient.mk x) = f x := rfl
    refine ⟨LinearEquiv.ofBijective q ⟨?_, ?_⟩⟩
    · intro a b hab
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective W a
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective W b
      rw [qmk, qmk] at hab
      apply (Submodule.Quotient.eq W).mpr
      exact fker.ge (LinearMap.mem_ker.mpr (by rw [map_sub, hab, sub_self]))
    · intro b
      obtain ⟨x, rfl⟩ := fs b
      exact ⟨_, qmk x⟩
  let _ : Module (Polynomial R) D := Module.compHom D (aeval T).toRingHom
  let _ : IsScalarTower R (Polynomial R) D :=
    { smul_assoc := fun r p x => by
        change (aeval T (r • p)) x = r • (aeval T p) x
        rw [map_smul]
        rfl }
  let _ : SMulCommClass (Polynomial R) R D :=
    { smul_comm := fun p r x => (aeval T p).map_smul r x }
  have act (p : Polynomial R) : Algebra.lsmul R R D p = aeval T p := rfl
  refine ⟨{ RM := D
            underIso := ⟨LinearEquiv.refl R D⟩
            fiber0Iso := ?_
            fiber1Iso := ?_ }⟩
  · rw [act, aeval_X]
    exact fib0
  · rw [act, map_sub, aeval_X, map_one]
    exact fib1
