import OMAStatements.S_mo_102013
import Mathlib

/-!
Every claim is an identity (or a consequence of identities) in a commutative ring.
We put on `C.R` the `CommRing` structure given by the operations of `C`, restate each
goal with the usual notation (`show`, which is a definitional unfolding), and close it
with `ring` or `linear_combination`. The blow-up statement for a second ring `S` only
needs associativity, commutativity and the regularity of `g`.
-/

open OMA.S_mo_102013 in
theorem OMA.solution : type_of% @OMA.S_mo_102013.main := by
  intro C
  have hadd0 : ∀ a : C.R, C.add a C.zero = a := fun a => by
    rw [C.add_comm]; exact C.zero_add a
  have hmul1 : ∀ a : C.R, C.mul a C.one = a := fun a => by
    rw [C.mul_comm]; exact C.one_mul a
  have hrd : ∀ a b c : C.R, C.mul (C.add a b) c = C.add (C.mul a c) (C.mul b c) :=
    fun a b c => by
      rw [C.mul_comm (C.add a b) c, C.left_distrib, C.mul_comm c a, C.mul_comm c b]
  have hnac : ∀ a : C.R, C.add (C.neg a) a = C.zero := fun a => by
    rw [C.add_comm]; exact C.add_neg_cancel a
  have hmz : ∀ a : C.R, C.mul a C.zero = C.zero := fun a => by
    calc C.mul a C.zero
        = C.add (C.add (C.mul a C.zero) (C.mul a C.zero)) (C.neg (C.mul a C.zero)) := by
          rw [C.add_assoc, C.add_neg_cancel, hadd0]
      _ = C.add (C.mul a C.zero) (C.neg (C.mul a C.zero)) := by
          rw [← C.left_distrib, C.zero_add]
      _ = C.zero := C.add_neg_cancel _
  have hzm : ∀ a : C.R, C.mul C.zero a = C.zero := fun a => by
    rw [C.mul_comm]; exact hmz a
  let _ : CommRing C.R :=
    { add := C.add, zero := C.zero, neg := C.neg, mul := C.mul, one := C.one,
      add_assoc := C.add_assoc, zero_add := C.zero_add, add_zero := hadd0,
      add_comm := C.add_comm, mul_assoc := C.mul_assoc, one_mul := C.one_mul,
      mul_one := hmul1, left_distrib := C.left_distrib, right_distrib := hrd,
      zero_mul := hzm, mul_zero := hmz, mul_comm := C.mul_comm,
      neg_add_cancel := hnac,
      nsmul := @nsmulRec C.R ⟨C.zero⟩ ⟨C.add⟩,
      zsmul := @zsmulRec C.R ⟨C.zero⟩ ⟨C.add⟩ ⟨C.neg⟩ (@nsmulRec C.R ⟨C.zero⟩ ⟨C.add⟩) }
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩⟩
  -- Part 1
  · intro x y z
    refine ⟨?_, ?_⟩
    · show x + -x = 0
      ring
    · constructor
      · intro h
        have h00 : x * x + y * -z = 0 := h 0 0
        show x * x = y * z
        linear_combination h00
      · intro h i j
        have h' : x * x = y * z := h
        fin_cases i <;> fin_cases j
        · show x * x + y * -z = 0
          linear_combination h'
        · show x * y + y * -x = 0
          ring
        · show -z * x + -x * -z = 0
          ring
        · show -z * y + -x * -x = 0
          linear_combination h'
  · intro y t
    show (-(y * t)) * (-(y * t)) = y * (y * (t * t)) ∧
      ∀ i : Fin 2, mat2Vec C (sl2Mat C (-(y * t)) y (y * (t * t)))
        (fun j => if j.val = 0 then 1 else t) i = 0
    refine ⟨by ring, fun i => ?_⟩
    fin_cases i
    · show -(y * t) * 1 + y * t = 0
      ring
    · show -(y * (t * t)) * 1 + -(-(y * t)) * t = 0
      ring
  · intro z s
    show (-(z * s)) * (-(z * s)) = z * (s * s) * z ∧
      ∀ i : Fin 2, mat2Vec C (sl2Mat C (-(z * s)) (z * (s * s)) z)
        (fun j => if j.val = 0 then s else 1) i = 0
    refine ⟨by ring, fun i => ?_⟩
    fin_cases i
    · show -(z * s) * s + z * (s * s) * 1 = 0
      ring
    · show -z * s + -(-(z * s)) * 1 = 0
      ring
  · intro y z s t hst
    have hst' : s * t = 1 := hst
    refine ⟨⟨fun hz => ?_, fun hy => ?_⟩, fun hz => ?_⟩
    · have hz' : z = y * (t * t) := hz
      show y = z * (s * s)
      linear_combination (-(s * s)) * hz' + (-(y * (1 + s * t))) * hst'
    · have hy' : y = z * (s * s) := hy
      show z = y * (t * t)
      linear_combination (-(t * t)) * hy' + (-(z * (1 + s * t))) * hst'
    · have hz' : z = y * (t * t) := hz
      show (-(y * t), y, y * (t * t)) = (-(z * s), z * (s * s), z)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show -(y * t) = -(z * s)
        linear_combination s * hz' + (y * t) * hst'
      · show y = z * (s * s)
        linear_combination (-(s * s)) * hz' + (-(y * (1 + s * t))) * hst'
      · show y * (t * t) = z
        linear_combination (-1 : C.R) * hz'
  -- Part 2
  · intro y t
    show (-(y * t) = y * -t ∧ y * (t * t) = y * (t * t) ∧ -t * -t = t * t) ∧ y = y ∧ - -t = t
    exact ⟨⟨by ring, rfl, by ring⟩, rfl, by ring⟩
  · intro x y z X Z h
    obtain ⟨h1, h2, h3⟩ := h
    have h1' : x = y * X := h1
    have h2' : z = y * Z := h2
    have h3' : X * X = Z := h3
    refine ⟨?_, ?_, ?_, ?_⟩
    · show x * x = y * z
      linear_combination (x + y * X) * h1' + (-y) * h2' + (y * y) * h3'
    · show (-(y * -X), y, y * (-X * -X)) = (x, y, z)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show -(y * -X) = x
        linear_combination (-1 : C.R) * h1'
      · rfl
      · show y * (-X * -X) = z
        linear_combination (-1 : C.R) * h2' + y * h3'
    · show - -X = X
      ring
    · show -X * -X = Z
      linear_combination h3'
  · intro z s
    show (-(z * s) = z * -s ∧ z * (s * s) = z * (s * s) ∧ -s * -s = s * s) ∧ z = z ∧ - -s = s
    exact ⟨⟨by ring, rfl, by ring⟩, rfl, by ring⟩
  · intro x y z X Y h
    obtain ⟨h1, h2, h3⟩ := h
    have h1' : x = z * X := h1
    have h2' : y = z * Y := h2
    have h3' : X * X = Y := h3
    refine ⟨?_, ?_, ?_, ?_⟩
    · show x * x = y * z
      linear_combination (x + z * X) * h1' + (-z) * h2' + (z * z) * h3'
    · show (-(z * -X), z * (-X * -X), z) = (x, y, z)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show -(z * -X) = x
        linear_combination (-1 : C.R) * h1'
      · show z * (-X * -X) = y
        linear_combination (-1 : C.R) * h2' + z * h3'
      · rfl
    · show - -X = X
      ring
    · show -X * -X = Y
      linear_combination h3'
  · intro x y z Y Z h
    obtain ⟨h1, h2, h3⟩ := h
    have h1' : y = x * Y := h1
    have h2' : z = x * Z := h2
    have h3' : Y * Z = 1 := h3
    refine ⟨?_, ?_, ?_⟩
    · show x * x = y * z
      linear_combination (-z) * h1' + (-(x * Y)) * h2' + (-(x * x)) * h3'
    · show x = y * Z ∧ z = y * (Z * Z) ∧ Z * Z = Z * Z
      refine ⟨?_, ?_, rfl⟩
      · linear_combination (-Z) * h1' + (-x) * h3'
      · linear_combination h2' + (-(Z * Z)) * h1' + (-(x * Z)) * h3'
    · show x = z * Y ∧ y = z * (Y * Y) ∧ Y * Y = Y * Y
      refine ⟨?_, ?_, rfl⟩
      · linear_combination (-Y) * h2' + (-x) * h3'
      · linear_combination h1' + (-(Y * Y)) * h2' + (-(x * Y)) * h3'
  · intro y t
    show (-(y * t), y, y * (t * t)) = (0, 0, 0) ↔ y = 0
    constructor
    · intro h
      exact congrArg (fun p => p.2.1) h
    · intro h
      rw [h]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show -(0 * t) = (0 : C.R)
        ring
      · rfl
      · show (0 : C.R) * (t * t) = 0
        ring
  · intro z s
    show (-(z * s), z * (s * s), z) = (0, 0, 0) ↔ z = 0
    constructor
    · intro h
      exact congrArg (fun p => p.2.2) h
    · intro h
      rw [h]
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show -(0 * s) = (0 : C.R)
        ring
      · show (0 : C.R) * (s * s) = 0
        ring
      · rfl
  -- Part 3
  · intro x y z yinv hN hinv
    have hN' : x * x = y * z := hN
    have hinv' : y * yinv = 1 := hinv
    refine ⟨?_, fun y' t h => ?_⟩
    · show (-(y * -(x * yinv)), y, y * (-(x * yinv) * -(x * yinv))) = (x, y, z)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show -(y * -(x * yinv)) = x
        linear_combination x * hinv'
      · rfl
      · show y * (-(x * yinv) * -(x * yinv)) = z
        linear_combination (y * yinv ^ 2) * hN' + (z * (y * yinv + 1)) * hinv'
    · have h' : (-(y' * t), y', y' * (t * t)) = (x, y, z) := h
      have h1 : -(y' * t) = x := congrArg (fun p => p.1) h'
      have h2 : y' = y := congrArg (fun p => p.2.1) h'
      refine ⟨h2, ?_⟩
      show t = -(x * yinv)
      linear_combination (-yinv) * h1 + (-(yinv * t)) * h2 + (-t) * hinv'
  · intro x y z zinv hN hinv
    have hN' : x * x = y * z := hN
    have hinv' : z * zinv = 1 := hinv
    refine ⟨?_, fun z' s h => ?_⟩
    · show (-(z * -(x * zinv)), z * (-(x * zinv) * -(x * zinv)), z) = (x, y, z)
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show -(z * -(x * zinv)) = x
        linear_combination x * hinv'
      · show z * (-(x * zinv) * -(x * zinv)) = y
        linear_combination (z * zinv ^ 2) * hN' + (y * (z * zinv + 1)) * hinv'
      · rfl
    · have h' : (-(z' * s), z' * (s * s), z') = (x, y, z) := h
      have h1 : -(z' * s) = x := congrArg (fun p => p.1) h'
      have h3 : z' = z := congrArg (fun p => p.2.2) h'
      refine ⟨h3, ?_⟩
      show s = -(x * zinv)
      linear_combination (-zinv) * h1 + (-(zinv * s)) * h3 + (-s) * hinv'
  · intro x y z xinv hN hinv
    have hN' : x * x = y * z := hN
    have hinv' : x * xinv = 1 := hinv
    show y * (z * (xinv * xinv)) = 1 ∧ z * (y * (xinv * xinv)) = 1 ∧
      -(x * (y * (xinv * xinv))) * -(x * (z * (xinv * xinv))) = 1 ∧
      z = y * (-(x * (z * (xinv * xinv))) * -(x * (z * (xinv * xinv))))
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-(xinv ^ 2)) * hN' + (x * xinv + 1) * hinv'
    · linear_combination (-(xinv ^ 2)) * hN' + (x * xinv + 1) * hinv'
    · linear_combination (-(x ^ 2 * xinv ^ 4)) * hN' +
        ((x * xinv + 1) * (x ^ 2 * xinv ^ 2 + 1)) * hinv'
    · linear_combination (x ^ 2 * z * xinv ^ 4) * hN' +
        (-(z * (x * xinv + 1) * (x ^ 2 * xinv ^ 2 + 1))) * hinv'
  -- Part 4
  · show (0 + 0) + 0 = (0 : C.R)
    ring
  · intro i j
    have e0 : sl3MinNilp C i 0 = 0 := if_neg (fun h => absurd h.2 (by decide))
    have e1 : sl3MinNilp C i 1 = 0 := if_neg (fun h => absurd h.2 (by decide))
    have e2 : sl3MinNilp C 2 j = 0 := if_neg (fun h => absurd h.1 (by decide))
    show (sl3MinNilp C i 0 * sl3MinNilp C 0 j + sl3MinNilp C i 1 * sl3MinNilp C 1 j) +
      sl3MinNilp C i 2 * sl3MinNilp C 2 j = 0
    rw [e0, e1, e2]
    ring
  · intro a
    refine ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩
    · have e0 : sl3MinNilp C i 0 = 0 := if_neg (fun h => absurd h.2 (by decide))
      have e1 : sl3MinNilp C i 1 = 0 := if_neg (fun h => absurd h.2 (by decide))
      show (sl3MinNilp C i 0 * 1 + sl3MinNilp C i 1 * a) + sl3MinNilp C i 2 * 0 = 0
      rw [e0, e1]
      ring
    · have e1 : sl3MinNilp C i 1 = 0 := if_neg (fun h => absurd h.2 (by decide))
      show (sl3MinNilp C i 0 * 0 + sl3MinNilp C i 1 * 1) + sl3MinNilp C i 2 * 0 = 0
      rw [e1]
      ring
    · fin_cases i
      · show ((0 : C.R) * 0 + 0 * 0) + 1 * 1 = 1 + -(a * 0)
        ring
      · show ((0 : C.R) * 0 + 0 * 0) + 0 * 1 = a + -(a * 1)
        ring
      · show ((0 : C.R) * 0 + 0 * 0) + 0 * 1 = 0 + -(a * 0)
        ring
  · intro a b hab lam h
    have h0 : (1 : C.R) = lam * 1 := h 0
    have h1 : a = lam * b := h 1
    exact hab (by linear_combination h1 + (-b) * h0)
  · intro hne
    refine ⟨hne, fun lam h => ?_, fun Z hZ i j => ?_⟩
    · have h0 : (1 : C.R) = lam * 1 := h 0
      have h1 : (0 : C.R) = lam * 1 := h 1
      exact hne (by show (1 : C.R) = 0; linear_combination h0 - h1)
    · have h' : sl3MinNilp C i j = 1 * Z i j := hZ i j
      linear_combination (-1 : C.R) * h'
  · intro S _ k g uinv phi_f u hreg hphi hinv
    refine ⟨fun i => ?_, fun r hr i => ?_⟩
    · rw [hphi k, hphi i, S.mul_comm (S.mul (u i) uinv), S.mul_assoc g, ← S.mul_assoc (u k),
        S.mul_comm (u k) (u i), S.mul_assoc (u i), hinv, S.mul_comm (u i) S.one, S.one_mul]
    · have h1 : S.mul g (S.mul (r i) (u k)) = S.mul g (u i) := by
        have h := hr i
        rw [hphi k, hphi i] at h
        rw [← h, ← S.mul_assoc, ← S.mul_assoc, S.mul_comm g (r i)]
      have h2 : S.mul (r i) (u k) = u i := hreg _ _ h1
      rw [← h2, S.mul_assoc, hinv, S.mul_comm, S.one_mul]
