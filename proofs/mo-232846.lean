import OMAStatements.S_mo_232846
import Mathlib

/-!
For du = x + y, use the sum of the two mixed cups with u and the
preceding cup of u with itself. Repeated terms cancel in pairs.
Transport vanishing across quasi-isomorphisms and use integer
multiplication for the integral example.
-/

open OMA.S_mo_232846 in
theorem OMA.solution : type_of% @OMA.S_mo_232846.main := by
  have part : Part1SteenrodOpsWellDefined := by
    intro K i
    have right (x) : K.add x K.zero = x := by rw [K.add_comm, K.zero_add]
    have lc (x y z) : K.add x (K.add y z) = K.add y (K.add x z) := by
      rw [← K.add_assoc, K.add_comm x y, K.add_assoc]
    have cancel (x y) : K.add x (K.add x y) = y := by
      rw [← K.add_assoc, K.add_self, K.zero_add]
    have l (j x) : K.cup j K.zero x = K.zero := by
      simpa only [K.add_self] using K.cup_add_left j K.zero K.zero x
    have r (j x) : K.cup j x K.zero = K.zero := by
      simpa only [K.add_self] using K.cup_add_right j x K.zero K.zero
    constructor
    · intro x hx
      unfold IsCocycle at *
      cases i <;> simp [K.d_cup_zero, K.d_cup_succ, hx, l, r, K.add_self]
    · rintro x y hx hy ⟨u,hu⟩
      unfold IsCocycle at hx hy
      let z := K.add (K.cup i x u) (K.cup i u y)
      cases i with
      | zero =>
        refine ⟨z, ?_⟩
        simp [z, K.d_add, K.d_cup_zero, hx, hy, hu, l, r, K.cup_add_left,
          K.cup_add_right, K.zero_add, right, K.add_assoc, cancel]
      | succ i =>
        refine ⟨K.add z (K.cup i u u), ?_⟩
        have sq : K.d (K.cup i u u) =
            K.add (K.cup i (K.d u) u) (K.cup i u (K.d u)) := by
          cases i with
          | zero => exact K.d_cup_zero _ _
          | succ j => rw [K.d_cup_succ, K.add_self, right]
        simp only [z, K.d_add, sq, K.d_cup_succ, hx, hy, hu, l, r,
          K.cup_add_left, K.cup_add_right, K.zero_add, right]
        simp only [K.add_assoc, K.add_comm, lc, cancel]
  have strict (K : CupIAlg) (h : StrictBinaryData K) : HasVanishingHigherOps K :=
    fun i x _ => ⟨K.d x, (K.d_d x).trans (h.2 i x x).symm⟩
  have step {K L : CupIAlg} (f : CupIMap K L) (hf : IsQuasiIso f) :
      HasVanishingHigherOps K ↔ HasVanishingHigherOps L := by
    constructor
    · intro h i y hy
      obtain ⟨x,hx,e⟩ := hf.2 y hy
      obtain ⟨u,hu⟩ := h i x hx
      have hz : f.fn K.zero = L.zero := by
        simpa only [K.add_self, L.add_self] using f.map_add x x
      have hfx : IsCocycle L (f.fn x) := by
        unfold IsCocycle at *
        rw [← f.map_d, hx, hz]
      obtain ⟨v,hv⟩ := (part L (i+1)).2 _ _ hfx hy e
      refine ⟨L.add (f.fn u) v, ?_⟩
      rw [L.d_add, ← f.map_d, hu, f.map_cup, hv, ← L.add_assoc, L.add_self, L.zero_add]
    · intro h i x hx
      apply hf.1 _ ((part K (i+1)).1 x hx)
      rw [f.map_cup]
      apply h
      unfold IsCocycle at *
      rw [← f.map_d, hx]
      simpa only [K.add_self, L.add_self] using f.map_add x x
  have zig (K L : CupIAlg) (h : ZigzagQuasiIso K L) :
      HasVanishingHigherOps K ↔ HasVanishingHigherOps L := by
    induction h with
    | refl => exact Iff.rfl
    | fwd f hf _ ih => exact (step f hf).trans ih
    | bwd f hf _ ih => exact (step f hf).symm.trans ih
  refine ⟨part, ⟨strict, zig, fun K A h e => (zig K A e).mpr (strict A h)⟩,
    fun _ _ a b => a*b, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ a => one_mul a, fun _ a => mul_one a, fun _ _ a b => mul_comm a b,
      fun _ _ _ a b c => mul_assoc a b c, fun _ _ a b c => add_mul a b c,
      fun _ _ a b c => mul_add a b c⟩
  · intro i k a b h
    unfold SameClass at h
    unfold square
    cases 2*i-k with
    | zero => simp [reducedCup, Int.mul_emod, h]
    | succ n => simp [reducedCup]
  · intro i k a h
    have e : 2*i-k = (2*i-k-1)+1 := by omega
    rw [square, if_pos h.le, e, reducedCup]
  · intro i _
    refine ⟨1, by unfold SameClass; decide, ?_⟩
    simp [square, reducedCup, SameClass]
