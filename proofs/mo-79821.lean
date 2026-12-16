import OMAStatements.S_mo_79821
import Mathlib

/-!
Test equality against all left multipliers using faithfulness. The orthogonal
projection has the same pairings as its input against the subalgebra, which
forces the bimodule laws. On matrices use diagonal projection and averaging
under the interchange of basis vectors.
-/

open OMA.S_mo_79821 in
theorem OMA.solution : type_of% @OMA.S_mo_79821.main := by
  have sub {R : CommRingData} {M : StarAlg R} (φ : LinearFunc M)
      (x y b : M.Carrier) :
      φ.toFun (M.mul b (M.add x (M.neg y))) = R.zero ↔
        φ.toFun (M.mul b x) = φ.toFun (M.mul b y) := by
    have z := φ.map_add (M.mul b M.zero) (M.mul b M.zero)
    rw [← M.left_distrib, M.add_zero] at z
    have hz : φ.toFun (M.mul b M.zero) = R.zero := by
      let u := φ.toFun (M.mul b M.zero)
      change u = R.add u u at z
      calc
        u = R.add u R.zero := (R.add_zero _).symm
        _ = R.add u (R.add u (R.neg u)) := by rw [R.add_neg]
        _ = R.zero := by rw [← R.add_assoc, ← z, R.add_neg]
    have h : R.add (φ.toFun (M.mul b y)) (φ.toFun (M.mul b (M.neg y))) = R.zero := by
      rw [← φ.map_add, ← M.left_distrib, M.add_neg, hz]
    rw [M.left_distrib, φ.map_add]
    constructor
    · intro e
      calc
        _ = R.add (φ.toFun (M.mul b x)) R.zero := (R.add_zero _).symm
        _ = R.add (φ.toFun (M.mul b x)) (R.add (φ.toFun (M.mul b (M.neg y)))
          (φ.toFun (M.mul b y))) := by rw [R.add_comm _ (φ.toFun (M.mul b y)), h]
        _ = _ := by rw [← R.add_assoc, e, R.zero_add]
    · intro e
      rw [e, h]
  have cancel {R : CommRingData} {M : StarAlg R} (x y : M.Carrier)
      (h : M.add x (M.neg y) = M.zero) : x = y := by
    calc
      x = M.add x (M.add (M.neg y) y) := by rw [M.add_comm (M.neg y), M.add_neg, M.add_zero]
      _ = y := by rw [← M.add_assoc, h, M.zero_add]
  have sep {R : CommRingData} {M : StarAlg R} {φ : LinearFunc M} (hf : IsFaithful φ)
      (x y : M.Carrier) (h : ∀ b, φ.toFun (M.mul b x) = φ.toFun (M.mul b y)) : x = y :=
    cancel (M := M) x y (hf _ fun b => (sub φ x y _).2 (h (M.star b)))
  have uniqueE {R : CommRingData} {M : StarAlg R} {A : SubStarAlg M}
      {φ : LinearFunc M} (hf : IsFaithful φ) (E F : CondExp M A)
      (he : PreservesState E φ) (hf' : PreservesState F φ) (x : M.Carrier) :
      E.toFun x = F.toFun x := by
    apply sep hf
    intro b
    rw [← he, E.bimod_right _ _ (E.range_mem x), ← E.bimod_left _ _ (E.range_mem b),
      he, ← hf' (M.mul (E.toFun b) x), F.bimod_left _ _ (E.range_mem b),
      ← E.bimod_right _ _ (F.range_mem x), he]
  have central {R : CommRingData} {M : StarAlg R} {A : SubStarAlg M}
      {φ : LinearFunc M} (hc : IsAbelianSub A) (E : CondExp M A)
      (he : PreservesState E φ) (a : M.Carrier) (ha : A.mem a) : InCentralizer φ a := by
    intro x
    rw [← he, E.bimod_left _ _ ha, hc _ _ ha (E.range_mem x),
      ← E.bimod_right _ _ ha, he]
  have fixed {R : CommRingData} {M : StarAlg R} {φ : LinearFunc M}
      (hf : IsFaithful φ) (σ : ModularAut M φ) (a : M.Carrier) :
      InCentralizer φ a ↔ σ.toFun a = a := by
    constructor
    · intro h
      exact sep hf _ _ fun b => (σ.kms a b).symm.trans (h b)
    · intro h b
      rw [σ.kms, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R M A hc
    constructor
    · intro φ hf
      refine ⟨uniqueE hf, central hc, ?_⟩
      intro σ
      refine ⟨fixed hf σ, ?_⟩
      intro E he
      have fixA (a : M.Carrier) (ha : A.mem a) := (fixed hf σ a).1 (central hc E he a ha)
      refine ⟨fixA, ?_⟩
      intro x
      apply sep hf
      intro b
      rw [← he, E.bimod_right _ _ (E.range_mem _), ← E.bimod_left _ _ (E.range_mem b),
        he, ← σ.kms x, ← central hc E he _ (E.range_mem b) x,
        ← he (M.mul (E.toFun b) x), E.bimod_left _ _ (E.range_mem b),
        ← E.bimod_right _ _ (E.range_mem x), he]
    · intro E ψ hE hψ
      let φ : LinearFunc M := {
        toFun := fun x => ψ.toFun (E.toFun x)
        map_add := fun x y => by rw [E.map_add, ψ.map_add]
        map_smul := fun r x => by rw [E.map_smul, ψ.map_smul] }
      have he : PreservesState E φ := fun x => congrArg ψ.toFun (E.idemp _ (E.range_mem x))
      refine ⟨φ, ?_, he, central hc E he⟩
      intro x hx
      apply hE
      intro y
      apply hψ _ (E.range_mem _)
      intro b hb
      rw [← E.bimod_left _ _ (A.star_mem hb), ← M.mul_assoc,
        ← M.star_mul]
      exact hx (M.mul y b)
  · intro R M τ hf ht
    exact ⟨fun σ x => (fixed hf σ x).1 (ht x), fun _ _ a _ => ht a⟩
  · intro R M A φ _ hf hon herm hc P
    have test (b x) (hb : A.mem b) :
        φ.toFun (M.mul b (P.proj x)) = φ.toFun (M.mul b x) := by
      have h := (sub φ x (P.proj x) _).1 (P.orth x (M.star b) (A.star_mem hb))
      rw [M.star_star] at h
      exact h.symm
    have eq (x y) (hx : A.mem x) (hy : A.mem y)
        (h : ∀ b, A.mem b → φ.toFun (M.mul b x) = φ.toFun (M.mul b y)) : x = y :=
      cancel (M := M) x y (hon _ (A.add_mem hx (A.neg_mem hy))
        fun b hb => (sub φ x y _).2 (h _ (A.star_mem hb)))
    have he (x) : φ.toFun (P.proj x) = φ.toFun x := by
      have h := test _ x A.one_mem
      rw [M.one_mul, M.one_mul] at h
      exact h
    let E : CondExp M A := {
      toFun := P.proj
      range_mem := P.proj_mem
      map_add := by
        intro x y
        apply eq _ _ (P.proj_mem _) (A.add_mem (P.proj_mem _) (P.proj_mem _))
        intro b hb
        rw [test _ _ hb, M.left_distrib, M.left_distrib, φ.map_add, φ.map_add,
          test _ _ hb, test _ _ hb]
      map_smul := by
        intro r x
        apply eq _ _ (P.proj_mem _) (A.smul_mem r (P.proj_mem _))
        intro b hb
        rw [test _ _ hb, M.smul_mul_right, M.smul_mul_right,
          φ.map_smul, φ.map_smul, test _ _ hb]
      idemp := fun a ha => eq _ _ (P.proj_mem _) ha (fun b hb => test b a hb)
      bimod_left := by
        intro a x ha
        apply eq _ _ (P.proj_mem _) (A.mul_mem ha (P.proj_mem _))
        intro b hb
        rw [test _ _ hb, ← M.mul_assoc, ← M.mul_assoc, test _ _ (A.mul_mem hb ha)]
      bimod_right := by
        intro x a ha
        apply eq _ _ (P.proj_mem _) (A.mul_mem (P.proj_mem _) ha)
        intro b hb
        rw [test _ _ hb, ← M.mul_assoc, ← M.mul_assoc, ← hc a ha, ← hc a ha (M.mul b (P.proj x)),
          ← M.mul_assoc, ← M.mul_assoc, test _ _ (A.mul_mem ha hb)]
      preserves_star := by
        intro x
        apply eq _ _ (P.proj_mem _) (A.star_mem (P.proj_mem _))
        intro b hb
        rw [test _ _ hb, hc b hb, hc b hb, ← M.star_star b,
          ← M.star_mul, ← M.star_mul, herm, herm, test _ _ (A.star_mem hb)] }
    exact ⟨E, he, fun _ => rfl, fun F hF => uniqueE hf F E hF he⟩
  · have hd : IsMasa diagSub := by
      constructor
      · intro x y hx hy
        change x.b = 0 ∧ x.c = 0 at hx
        change y.b = 0 ∧ y.c = 0 at hy
        change mat2Mul x y = mat2Mul y x
        simp [mat2Mul, hx.1, hx.2, hy.1, hy.2, mul_comm]
      · intro x h
        have e := h (Mat2.mk 1 0 0 0) ⟨rfl, rfl⟩
        change mat2Mul ⟨1,0,0,0⟩ x = mat2Mul x ⟨1,0,0,0⟩ at e
        simp [mat2Mul] at e
        exact ⟨e.1, e.2.symm⟩
    let u := Mat2.mk 0 1 1 0
    have hu : symOffSub.mem u := ⟨rfl, rfl⟩
    have hs : IsMasa symOffSub := by
      constructor
      · intro x y hx hy
        change x.a = x.d ∧ x.b = x.c at hx
        change y.a = y.d ∧ y.b = y.c at hy
        change mat2Mul x y = mat2Mul y x
        simp [mat2Mul, hx.1, hx.2, hy.1, hy.2, mul_comm, add_comm]
      · intro x h
        have e := h u hu
        change mat2Mul u x = mat2Mul x u at e
        simp [mat2Mul, u] at e
        exact ⟨e.2.2.1, e.2.2.2⟩
    let D : CondExp mat2Alg diagSub := {
      toFun := fun x => ⟨x.a, 0, 0, x.d⟩
      map_add := fun x y => by simp [mat2Alg, mat2Add]
      map_smul := fun (r : Rat) x => by simp [mat2Alg, mat2Smul]
      range_mem := fun _ => ⟨rfl, rfl⟩
      idemp := fun x hx => by
        change x.b = 0 ∧ x.c = 0 at hx
        change Mat2.mk x.a 0 0 x.d = Mat2.mk x.a x.b x.c x.d
        rw [hx.1, hx.2]
      bimod_left := fun a x ha => by
        change a.b = 0 ∧ a.c = 0 at ha
        simp [mat2Alg, mat2Mul, ha.1, ha.2]
      bimod_right := fun x a ha => by
        change a.b = 0 ∧ a.c = 0 at ha
        simp [mat2Alg, mat2Mul, ha.1, ha.2]
      preserves_star := fun _ => rfl }
    let S : CondExp mat2Alg symOffSub := {
      toFun := fun x => ⟨(x.a+x.d)/2, (x.b+x.c)/2, (x.b+x.c)/2, (x.a+x.d)/2⟩
      range_mem := fun _ => ⟨rfl, rfl⟩
      map_add := fun x y => by
        simp only [mat2Alg, mat2Add, Mat2.mk.injEq]
        exact ⟨by ring, by ring, by ring, by ring⟩
      map_smul := fun (r : Rat) x => by
        simp only [mat2Alg, mat2Smul, Mat2.mk.injEq]
        exact ⟨by ring, by ring, by ring, by ring⟩
      idemp := fun x hx => by
        change x.a = x.d ∧ x.b = x.c at hx
        change Mat2.mk _ _ _ _ = Mat2.mk x.a x.b x.c x.d
        rw [hx.1, hx.2, Mat2.mk.injEq]
        exact ⟨by ring, by ring, by ring, by ring⟩
      bimod_left := fun a x ha => by
        change a.a = a.d ∧ a.b = a.c at ha
        simp only [mat2Alg, mat2Mul, ha.1, ha.2, Mat2.mk.injEq]
        exact ⟨by ring, by ring, by ring, by ring⟩
      bimod_right := fun x a ha => by
        change a.a = a.d ∧ a.b = a.c at ha
        simp only [mat2Alg, mat2Mul, ha.1, ha.2, Mat2.mk.injEq]
        exact ⟨by ring, by ring, by ring, by ring⟩
      preserves_star := fun x => by simp [mat2Alg, mat2Star, add_comm] }
    have faithful (φ : LinearFunc mat2Alg) (p q : Rat) (hp : p ≠ 0) (hq : q ≠ 0)
        (e : ∀ x : mat2Alg.Carrier, φ.toFun x = p*x.a + q*x.d) : IsFaithful φ := by
      intro x hx
      have a := hx (Mat2.mk 1 0 0 0)
      have b := hx (Mat2.mk 0 1 0 0)
      have c := hx (Mat2.mk 0 0 1 0)
      have d := hx (Mat2.mk 0 0 0 1)
      rw [e] at a b c d
      simp [mat2Alg, mat2Star, mat2Mul, ratRing, hp, hq] at a b c d
      change Mat2.mk x.a x.b x.c x.d = mat2Zero
      rw [a, b, c, d]
      rfl
    have ft := faithful trState (1/2) (1/2) (by norm_num) (by norm_num)
      (fun x => mul_add (1/2 : Rat) x.a x.d)
    have fp := faithful powersState (1/3) (2/3) (by norm_num) (by norm_num) (fun _ => rfl)
    have ep : PreservesState D powersState := fun _ => rfl
    have ne : ¬ symOffSub.mem (powersModAut.toFun u) := fun h =>
      (by norm_num : (1 / 2 : Rat) * 1 ≠ 2 * 1) h.2
    refine ⟨hd, hs, ft, ?_, ⟨D, fun _ => rfl⟩, ⟨S, ?_⟩, fp, ?_, central hd.1 D ep,
      ⟨D, ?_, ep⟩, ⟨u, hu, ne⟩, ?_⟩
    · intro x y
      change (1/2 : Rat) * (x.a*y.a+x.b*y.c+(x.c*y.b+x.d*y.d)) =
        (1/2 : Rat) * (y.a*x.a+y.b*x.c+(y.c*x.b+y.d*x.d))
      ring
    · intro x
      change (1/2 : Rat) * ((x.a+x.d)/2 + (x.a+x.d)/2) = (1/2 : Rat) * (x.a+x.d)
      ring
    · intro h
      apply ne
      rw [(fixed fp powersModAut u).1 (h u)]
      exact hu
    · intro x hx
      apply fp
      intro y
      rw [← ep, hx y]
      change (1/3 : Rat) * 0 + (2/3 : Rat) * 0 = 0
      simp
    · rintro ⟨E, he⟩
      apply ne
      rw [(fixed fp powersModAut u).1 (central hs.1 E he u hu)]
      exact hu
