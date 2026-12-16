import OMAStatements.S_mo_487024
import Mathlib

/-!
The central projection kills the kernel and hence is independent of the lift.
Factor the quadratic for the unordered pair and test the Jordan action at one.
-/

open OMA.S_mo_487024 in
theorem OMA.solution : type_of% @OMA.S_mo_487024.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K G R E P _ _ _ _ _ A B i p z l m pa ps pe aa as' sur ker za zs ze zi pz ne
    let L : E →ₗ[K] P := ⟨⟨p, pa⟩, ps⟩
    have subp (x y : E) : p (x - y) = p x - p y := map_sub L x y
    have suba (g : G) (x y : E) : A g (x - y) = A g x - A g y := by
      let T : E →ₗ[K] E := ⟨⟨A g, aa g⟩, as' g⟩
      exact map_sub T x y
    let C := centralProj z l m
    have add (x y : E) : C (x + y) = C x + C y := by
      unfold C centralProj
      rw [za, smul_add, add_sub_add_comm, smul_add]
    have sm (c : K) (x : E) : C (c • x) = c • C x := by
      unfold C centralProj
      rw [zs, smul_comm l c, ← smul_sub, smul_comm]
    have eqv (g : G) (x : E) : C (A g x) = A g (C x) := by
      unfold C centralProj
      rw [as', suba, as', ze]
    have kill (y : R) : C (i y) = 0 := by simp [C, centralProj, zi]
    have proj (x : E) : p (C x) = p x := by
      unfold C centralProj
      rw [ps, subp, pz, ps, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr ne.symm)]
    have same (x y : E) (h : p x = p y) : C x = C y := by
      obtain ⟨a, ha⟩ := ker (x - y) (by rw [subp, h, sub_self])
      rw [← sub_add_cancel x y, add, ← ha, kill, zero_add]
    refine ⟨⟨add, sm, eqv, kill, proj, ?_, fun x => same _ _ (proj x)⟩, ?_⟩
    · intro x
      obtain ⟨a, ha⟩ := ker (z x - m • x) (by rw [subp, pz, ps, sub_self])
      rw [← ha, zi, sub_self]
    · choose t ht using sur
      refine ⟨fun x => C (t x), fun x => (proj _).trans (ht x), ?_, ?_, ?_⟩
      · intro x y
        rw [← add]
        apply same
        rw [pa, ht, ht, ht]
      · intro c x
        rw [← sm]
        apply same
        rw [ps, ht, ht]
      · intro g x
        rw [← eqv]
        apply same
        rw [pe, ht, ht]
  · intro K _ a b c d
    constructor
    · rintro ⟨h, k⟩
      have e : (a - c) * (a - d) = 0 := by linear_combination a * h - k
      rcases mul_eq_zero.mp e with u | u
      · left
        exact ⟨sub_eq_zero.mp u, by linear_combination h - u⟩
      · right
        exact ⟨sub_eq_zero.mp u, by linear_combination h - u⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨rfl, rfl⟩
      · exact ⟨add_comm .., mul_comm ..⟩
  · intro K _ l
    refine ⟨by simp [jordanAction], fun _ => rfl, ?_⟩
    rintro ⟨s, hs, h⟩
    have e := congrArg Prod.fst (h 1)
    simp [jordanAction, hs] at e
