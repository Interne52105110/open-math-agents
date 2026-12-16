import OMAStatements.S_mo_289374
import Mathlib

/-!
The dimension bounds force all generic points to have zero stabilizer under very goodness.
Conversely density and the finite cover put each maximal fiber point below a good generic point.
-/

open OMA.S_mo_289374 in
theorem OMA.solution : type_of% @OMA.S_mo_289374.main := by
  intro X Y _ m r C
  let rk := fun x : X => (let _ : Field (C.K x) := C.field x; (C.A x).rank)
  have stab (x : X) : stabilizer C x = r - rk x := rfl
  have bound (y : Y) : C.dim y + rk (C.π y) ≤ C.baseDim (C.π y) + m := by
    let _ : Field (C.K (C.π y)) := C.field (C.π y)
    have h := C.fiberBound y
    rw [Matrix.rank_transpose] at h
    exact h
  constructor
  · intro h y
    obtain ⟨z, hz, hy⟩ := C.cover y
    have hg : stabilizer C (C.π z) = 0 := by
      by_contra hn
      have hh := h _ (Nat.pos_of_ne_zero hn) (C.π z) rfl
      rw [stab] at hh hn
      have height := C.height z hz
      have := bound z
      omega
    have hs : ({z} : Set Y) ⊆ {a : Y | stabilizer C (C.π a) = 0} :=
      Set.singleton_subset_iff.mpr hg
    exact closure_mono hs hy
  · intro hd n hn x hx
    let _ : Field (C.K x) := C.field x
    obtain ⟨y, hy, he⟩ := C.fiberGeneric x
    rw [Matrix.rank_transpose] at he
    change C.dim y + rk x = C.baseDim x + m at he
    let S := {z ∈ C.generic | stabilizer C (C.π z) = 0}
    have hs : S.Finite := C.finite.subset fun _ hz => hz.1
    have sub : {a : Y | stabilizer C (C.π a) = 0} ⊆ ⋃ z ∈ S, closure ({z} : Set Y) := by
      intro a ha
      obtain ⟨z, hz, haz⟩ := C.cover a
      have hr : rk (C.π a) ≤ rk (C.π z) := C.rankMono a z haz
      change stabilizer C (C.π a) = 0 at ha
      rw [stab] at ha
      exact Set.mem_iUnion₂.mpr ⟨z, ⟨hz, by rw [stab]; omega⟩, haz⟩
    have hm := closure_mono sub (hd y)
    rw [hs.closure_biUnion] at hm
    obtain ⟨z, hz, hyz⟩ := Set.mem_iUnion₂.mp hm
    rw [closure_closure] at hyz
    have hzero := hz.2
    have hne : y ≠ z := by
      rintro rfl
      rw [hy, hx] at hzero
      omega
    have hd' := C.drop y z hyz hne
    have hb := bound z
    have hl := C.baseLe (C.π z)
    rw [stab] at hx hzero
    omega
