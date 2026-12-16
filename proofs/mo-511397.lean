import OMAStatements.S_mo_511397
import Mathlib

/-!
Extend the orbit of the chosen vector by zero outside the subgroup
and evaluate at the identity. Expand both finite combinations by induction.
-/

open OMA.S_mo_511397 in
theorem OMA.solution : type_of% @OMA.S_mo_511397.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F G W _ _ _ _ K _ σ w l
    let f : CInd K σ := {
      toFun := fun g => if h : g ∈ K then σ.act ⟨g, h⟩ w else 0
      equivariant := by
        intro k g
        by_cases h : g ∈ K
        · rw [dif_pos (K.mul_mem k.property h), dif_pos h]
          exact σ.act_mul k ⟨g, h⟩ w
        · have hn : (k : G) * g ∉ K := fun t => h (by
            simpa using K.mul_mem (K.inv_mem k.property) t)
          rw [dif_neg hn, dif_neg h, map_zero]
      finSuppModK := by
        refine ⟨[1], fun g hg => ⟨1, by simp, ?_⟩⟩
        rw [inv_one, mul_one]
        by_contra hn
        exact hg (dif_neg hn) }
    let L := fun a : CInd K σ => l (a.toFun 1)
    have out (g : G) (h : g ∉ K) : L (cIndAct g f) = 0 := by
      change l (f.toFun (1 * g)) = 0
      rw [one_mul]
      exact (congrArg l (show f.toFun g = 0 from dif_neg h)).trans (map_zero l)
    have inside (k : K) : L (cIndAct (k : G) f) = l (σ.act k w) := by
      change l (f.toFun (1 * (k : G))) = _
      rw [one_mul]
      exact congrArg l (dif_pos k.property)
    refine ⟨f, L, ⟨?_, ?_⟩, out, inside, ?_, ?_⟩
    · intro a b c h
      unfold L
      rw [h, map_add]
    · intro c a b h
      unfold L
      rw [h, map_smul, smul_eq_mul]
    · intro h
      change L (cIndAct ((1 : K) : G) f) ≠ 0
      rw [inside, σ.act_one]
      exact h
    · intro a b g h
      apply out
      intro t
      apply h
      have u := K.mul_mem t (K.inv_mem b.property)
      rw [mul_inv_cancel_right] at u
      simpa using K.mul_mem (K.inv_mem a.property) u
  · intro F G W _ _ _ _ K σ f t l
    obtain ⟨S, h⟩ := f.finSuppModK
    refine ⟨S, fun g hg => h (t * g) ?_⟩
    intro e
    exact hg ((congrArg l e).trans (map_zero l))
  · intro F G V _ _ _ _ K π v l h
    have single (a b g : G) (ha : a * g * b ∉ K) :
        (l.comp (π.act a)) (π.act g (π.act b v)) = 0 := by
      have t := h _ ha
      rw [matrixCoeff, π.act_mul, π.act_mul] at t
      exact t
    refine ⟨single, ?_⟩
    intro xs ys g hy
    unfold matrixCoeff
    induction ys with
    | nil => simp [linCombDual]
    | cons p ys ih =>
      rcases p with ⟨c, a⟩
      have tail := ih (fun p hp => hy p (List.mem_cons_of_mem _ hp))
      have head : ∀ q ∈ xs, a * g * q.2 ∉ K := hy (c,a) (by simp)
      have z : (l.comp (π.act a)) (π.act g (linCombVec π v xs)) = 0 := by
        clear tail ih hy
        induction xs with
        | nil => simp [linCombVec]
        | cons q xs rec' =>
          rcases q with ⟨d,b⟩
          rw [linCombVec, map_add, map_smul, map_add, map_smul,
            single a b g (head (d,b) (by simp)), smul_zero, zero_add]
          exact rec' (fun q hq => head q (List.mem_cons_of_mem _ hq))
      rw [linCombDual, LinearMap.add_apply, LinearMap.smul_apply, z, tail, smul_zero, zero_add]
  · intro F G V _ _ _ _ K π v l h ne
    refine ⟨?_, fun u x => l (π.act x u), ?_, h, ?_⟩
    · intro g hg e
      apply ne
      rw [← e]
      exact h g hg
    · intro g x u
      exact congrArg l (π.act_mul x g u).symm
    · change l (π.act 1 v) ≠ 0
      rw [π.act_one]
      exact ne
