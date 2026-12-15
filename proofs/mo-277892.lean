import OMAStatements.S_mo_277892
import Mathlib

/-!
Exactness transfers vanishing and characterizes it by surjectivity and injectivity.
For sharpness take integer groups only in degree one below the cutoff, with section groups given by kernels.
-/

open OMA.S_mo_277892 in
theorem OMA.solution : type_of% @OMA.S_mo_277892.main := by
  constructor
  · intro S m h i hi y
    have hc : S.conn i (m-i) y = (S.addX (i+1) (m-i-1)).zero := by
      have hh : ∀ x : S.HX (i+1) (m-i-1), x = (S.addX (i+1) (m-i-1)).zero := by
        rw [show m-(i:ℤ)-1 = m-((i+1:ℕ):ℤ) from by push_cast; ring]
        exact h _ (by omega)
      exact hh _
    obtain ⟨x,rfl⟩ := (S.exact_XH i (m-i) y).mp hc
    rw [h i hi x]
    let _ := S.addX i (m-i)
    let _ := S.addXH i (m-i)
    exact (S.res i (m-i)).map_zero
  constructor
  · intro S m
    constructor
    · intro h i hi
      let k := m - 1 - i
      let _ := S.addX (i+1) (k-1)
      let _ := S.addX (i+1) k
      refine ⟨fun x => (S.exact_X _ _ x).mp (h i hi _), ?_⟩
      change Function.Injective (S.mulH (i+1) k)
      intro x y he
      apply sub_eq_zero.mp
      obtain ⟨z,hz⟩ := (S.exact_conn i k (x-y)).mp (by rw [map_sub,he]; exact sub_self _)
      rw [← hz, h i hi z]
      let _ := S.addXH i k
      exact (S.conn i k).map_zero
    · intro h i hi y
      let _ := S.addX (i+1) (m-1-i-1)
      let _ := S.addX (i+1) (m-1-i)
      obtain ⟨hs,hj⟩ := h i hi
      have hc := hj ((S.exact_conn i (m-1-i) (S.conn i (m-1-i) y)).mpr ⟨y,rfl⟩ |>.trans
        (S.mulH (i+1) (m-1-i)).map_zero.symm)
      obtain ⟨x,rfl⟩ := (S.exact_XH i _ y).mp hc
      exact (S.exact_X i _ x).mpr (hs x)
  · intro m
    let A (i : ℕ) (k : ℤ) : AddSubgroup ℤ :=
      if i = 1 ∧ k < m-1 then ⊤ else ⊥
    have trivialA (i : ℕ) (k : ℤ) (h : ¬ (i = 1 ∧ k < m-1)) (x : A i k) : x = 0 := by
      apply Subtype.ext
      have hx := x.property
      change (x.val : ℤ) ∈ A i k at hx
      simp only [A, if_neg h] at hx
      exact hx
    let F (i : ℕ) (k : ℤ) : A i (k-1) →+ A i k :=
      if h : i = 1 ∧ k < m-1 then
        { toFun := fun x => ⟨x.val, by rw [show A i k = ⊤ from if_pos h]; exact AddSubgroup.mem_top _⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      else 0
    have sur (i : ℕ) (k : ℤ) : Function.Surjective (F i k) := by
      intro x
      by_cases h : i = 1 ∧ k < m-1
      · refine ⟨⟨x.val,by simp [A,h.1,show k-1 < m-1 by omega]⟩,?_⟩
        unfold F
        rw [dif_pos h]
        rfl
      · exact ⟨0, (map_zero (F i k)).trans (trivialA i k h x).symm⟩
    let S : HyperplaneCohomSeq :=
      { HX := fun i k => A i k
        HXH := fun i k => (F (i+1) k).ker
        addX := fun _ _ => inferInstance
        addXH := fun _ _ => inferInstance
        mulH := F
        res := fun _ _ => 0
        conn := fun i k => (F (i+1) k).ker.subtype
        exact_X := fun i k x => iff_of_true rfl (sur i k x)
        exact_XH := by
          intro i k y
          constructor
          · intro hy
            exact ⟨0,Subtype.ext hy.symm⟩
          · rintro ⟨x,rfl⟩
            rfl
        exact_conn := by
          intro i k z
          exact ⟨fun h => ⟨⟨z,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.property⟩ }
    refine ⟨S,fun i hi x => trivialA i (m-i) (by omega) x,?_,fun i hi y => Subtype.ext (trivialA (i+1) (m-1-i-1) (by omega) y.val)⟩
    intro h
    let x : A 1 (m-1-↑(1:ℕ)) := ⟨1,by simp [A]⟩
    exact one_ne_zero (show (1:ℤ) = 0 from congrArg Subtype.val (h 1 le_rfl x))
