import OMAStatements.S_mo_442916
import Mathlib

/-!
Commute the shifted Cartan operators past E and F. The thick module has
a Jordan pair at each coordinate, and the zeroth coordinate prevents a
section. In the ordinary module the shifted operator is diagonal.
-/

open OMA.S_mo_442916 in
theorem OMA.solution : type_of% @OMA.S_mo_442916.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V M R l v
    let _ : Zero V := ⟨M.zero⟩
    let _ : Add V := ⟨M.add⟩
    let _ : Neg V := ⟨M.neg⟩
    let _ : AddCommGroup V := {
      zero := M.zero
      add := M.add
      neg := M.neg
      add_assoc := M.add_assoc
      zero_add := M.zero_add
      add_zero := fun a => (M.add_comm _ _).trans (M.zero_add a)
      add_comm := M.add_comm
      neg_add_cancel := fun a => (M.add_comm _ _).trans (M.add_neg a)
      nsmul := nsmulRec
      zsmul := zsmulRec }
    have shift (T : V → V) (d : Int)
        (ha : ∀ a b, T (a + b) = T a + T b)
        (hs : ∀ c a, T (M.smul c a) = M.smul c (T a))
        (hb : ∀ a, R.H (T a) + -T (R.H a) = M.smul d (T a)) :
        T 0 = 0 ∧ ∀ a, cartanShift R (l + d) (T a) = T (cartanShift R l a) := by
      have hz : T 0 = 0 := by simpa using (ha 0 0).symm
      have hn (a : V) : T (-a) = -T a := by
        apply eq_neg_of_add_eq_zero_left
        rw [← ha, neg_add_cancel, hz]
      refine ⟨hz, fun a => ?_⟩
      change R.H (T a) + -M.smul (l + d) (T a) = T (R.H a + -M.smul l a)
      rw [ha, hn, hs, M.add_smul, ← hb]
      change R.H (T a) + -(M.smul l (T a) + (R.H (T a) + -T (R.H a))) = _
      abel
    obtain ⟨he, e⟩ := shift R.E 2 R.E_add R.E_smul R.bracket_HE
    obtain ⟨hf, f⟩ := shift R.F (-2) R.F_add R.F_smul R.bracket_HF
    change R.E M.zero = M.zero at he
    change R.F M.zero = M.zero at hf
    constructor
    · intro h
      rw [sub_eq_add_neg, e, f, h, he, hf]
      exact ⟨rfl, rfl⟩
    · intro h
      rw [sub_eq_add_neg, e, e, f, f, h, he, hf]
      exact ⟨rfl, rfl⟩
  · intro l
    have pair (k : Nat) :
        cartanShift (thickVerma l) (l - 2 * Int.ofNat k) (fun _ => 0, basisVec k) =
          (basisVec k, fun _ => 0) ∧
        (basisVec k, fun _ => 0) ≠ thickSeqMod.zero ∧
        cartanShift (thickVerma l) (l - 2 * Int.ofNat k) (basisVec k, fun _ => 0) =
          thickSeqMod.zero := by
      refine ⟨?_, ?_, ?_⟩
      · apply Prod.ext <;> funext j <;> by_cases hj : j = k <;>
          simp [cartanShift, thickVerma, thickSeqMod, basisVec, hj]
      · intro h
        have hh := congrFun (congrArg Prod.fst h) k
        simp [basisVec, thickSeqMod] at hh
      · apply Prod.ext <;> funext j <;> by_cases hj : j = k <;>
          simp [cartanShift, thickVerma, thickSeqMod, basisVec, hj]
    refine ⟨pair, ?_, ?_⟩
    · intro h
      have a := pair 0
      exact a.2.1 (a.1.symm.trans (h _ _ (by rw [a.1, a.2.2])))
    · rintro ⟨g, hg⟩
      have hv : (stdVerma l).H (basisVec 0) = natSeqMod.smul l (basisVec 0) := by
        funext j
        cases j <;> simp [stdVerma, basisVec, natSeqMod]
      have h := g.map_H (basisVec 0)
      rw [hv, g.map_smul] at h
      have z := congrFun (congrArg Prod.fst h) 0
      have b : (g.toFun (basisVec 0)).2 = basisVec 0 := hg _
      change l * (g.toFun (basisVec 0)).1 0 =
        (l - 2 * Int.ofNat 0) * (g.toFun (basisVec 0)).1 0 + (g.toFun (basisVec 0)).2 0 at z
      rw [b] at z
      simp [basisVec] at z
  · have aux (p : Int → Int) (l a b : Int) (hne : a ≠ b) (ha : p a ≠ 0) (hb : p b ≠ 0)
        (h : nilssonRep.H p = intFunMod.smul l p) : False := by
      have h1 : 2 * a = l := mul_right_cancel₀ ha (congrFun h a)
      have h2 : 2 * b = l := mul_right_cancel₀ hb (congrFun h b)
      omega
    exact ⟨aux, fun l => aux (fun _ => 1) l 0 1 (by decide) one_ne_zero one_ne_zero⟩
  · intro l m v h
    funext j
    let a := l - 2 * Int.ofNat j
    have t := congrFun h j
    change a * (a * v j + -(m * v j)) + -(m * (a * v j + -(m * v j))) = 0 at t
    change a * v j + -(m * v j) = 0
    have u : (a - m) * (a * v j + -(m * v j)) = 0 := by linear_combination t
    rcases mul_eq_zero.mp u with r | r
    · rw [sub_eq_zero.mp r, add_neg_cancel]
    · exact r
