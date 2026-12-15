import OMAStatements.S_mo_315892
import Mathlib

/-!
Test against individual coordinates to establish nondegeneracy.
For an isotropic pair, shear the second vector towards a partner of the first,
then normalize the resulting form.
-/

open OMA.S_mo_315892 in
theorem OMA.solution : type_of% @OMA.S_mo_315892.main := by
  classical
  have standard (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (g : ℕ) :
      IsWeilPairing g ℓ (stdWeil g ℓ) ∧
      ∀ P : Fin (2 * g) → ZMod ℓ, P ≠ 0 → ∃ Q, stdWeil g ℓ P Q = 1 := by
    have partner (P : Fin (2 * g) → ZMod ℓ) (hp : P ≠ 0) :
        ∃ Q, stdWeil g ℓ P Q = 1 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
      change P i ≠ 0 at hi
      let k : Fin g := ⟨i.val / 2, by omega⟩
      let e : Fin (2*g) := ⟨2*k.val, by omega⟩
      let o : Fin (2*g) := ⟨2*k.val+1, by omega⟩
      refine ⟨fun j => if j = o then (P i)⁻¹ * (if i = e then 1 else 0)
        else if j = e then -(P i)⁻¹ * (if i = o then 1 else 0) else 0, ?_⟩
      unfold stdWeil
      rw [Finset.sum_eq_single k]
      · have eo : e ≠ o := by simp [e,o]
        have h : i = e ∨ i = o := by simp only [Fin.ext_iff,e,o,k]; omega
        change P e * (if o = o then _ else _) - P o * (if e = o then _ else _) = _
        rcases h with h | h
        · rw [if_pos rfl,if_neg eo,if_pos rfl,if_pos h,if_neg (h ▸ eo : i ≠ o),← h]
          simp [hi]
        · rw [if_pos rfl,if_neg eo,if_pos rfl,if_neg (h ▸ Ne.symm eo : i ≠ e),if_pos h,← h]
          simp [hi]
      · intro j _ hj
        simp only [e, o, Fin.mk.injEq]
        split_ifs <;> try omega
        all_goals ring
      · simp
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, partner⟩
    · intro u w v
      simp only [stdWeil, vAdd, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro c u v
      simp only [stdWeil, vSmul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro u v w
      simp only [stdWeil, vAdd, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro c u v
      simp only [stdWeil, vSmul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro u
      exact Finset.sum_eq_zero fun i _ => by ring
    · intro u hu
      obtain ⟨v,hv⟩ := partner u hu
      exact ⟨v, hv.symm ▸ one_ne_zero⟩
  have inj (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (n : ℕ) (P Q : Fin n → ZMod ℓ)
      (h : LinIndep2 P Q) (a b c d : ZMod ℓ)
      (he : a • P + b • Q = c • P + d • Q) : a = c ∧ b = d := by
    have hz : (a-c) • P + (b-d) • Q = 0 := by
      rw [sub_smul, sub_smul, sub_add_sub_comm, he, sub_self]
    exact ⟨sub_eq_zero.mp (h _ _ hz).1, sub_eq_zero.mp (h _ _ hz).2⟩
  refine ⟨standard, ?_, ?_, ?_, ?_⟩
  · intro ℓ _ g w hw P Q h
    obtain ⟨a,b,c,d,e,_⟩ := hw
    refine ⟨inj ℓ _ P Q h, ?_, ?_⟩
    · rintro ⟨_,⟨x,y,rfl⟩,_,⟨z,t,rfl⟩,hne⟩ hz
      have hq := e (vAdd P Q)
      rw [a,c,c,e,e,hz] at hq
      simp at hq
      apply hne
      simp only [a,b,c,d,e,hz,hq,mul_zero,add_zero]
    · intro hn
      exact ⟨P,⟨1,0,by funext i; simp [vAdd,vSmul]⟩,
        Q,⟨0,1,by funext i; simp [vAdd,vSmul]⟩,hn⟩
  · intro ℓ _ w hw P Q h hz
    have hp : P ≠ 0 := by
      intro he
      exact one_ne_zero (h 1 0 (by funext i; simp [vAdd,vSmul,he])).1
    obtain ⟨v,hv⟩ := hw.2.2.2.2.2 P hp
    let f : ZMod ℓ × ZMod ℓ → Fin (2*1) → ZMod ℓ := fun p => p.1 • P + p.2 • Q
    have hf : Function.Injective f := fun x y he =>
      Prod.ext (inj ℓ _ P Q h _ _ _ _ he).1 (inj ℓ _ P Q h _ _ _ _ he).2
    have hs := (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf, by simp [pow_two]⟩
    obtain ⟨⟨x,y⟩,rfl⟩ := hs.2 v
    apply hv
    change w P (vAdd (vSmul x P) (vSmul y Q)) = 0
    obtain ⟨_,_,a,b,c,_⟩ := hw
    rw [a,b,b,c,hz,mul_zero,mul_zero,add_zero]
  · intro ℓ _ g hg
    let P : Fin (2*g) → ZMod ℓ := fun i => if i.val = 0 then 1 else 0
    let Q : Fin (2*g) → ZMod ℓ := fun i => if i.val = 2 then 1 else 0
    refine ⟨P,Q,?_,?_⟩
    · intro a b he
      constructor
      · simpa [vAdd,vSmul,P,Q] using congrFun he ⟨0,by omega⟩
      · simpa [vAdd,vSmul,P,Q] using congrFun he ⟨2,by omega⟩
    · rintro m _ ⟨a,b,rfl⟩ _ ⟨c,d,rfl⟩
      suffices stdWeil g ℓ (vAdd (vSmul a P) (vSmul b Q)) (vAdd (vSmul c P) (vSmul d Q)) = 0 by
        rw [this,mul_zero]
      apply Finset.sum_eq_zero
      intro i _
      simp [vAdd,vSmul,P,Q,show 2*i.val+1 ≠ 2 by omega]
  · intro ℓ _ g _ P Q h
    have hp : P ≠ 0 := by
      intro he
      exact one_ne_zero (h 1 0 (by funext i; simp [vAdd,vSmul,he])).1
    obtain ⟨R,hr⟩ := (standard ℓ g).2 P hp
    obtain ⟨a,b,c,d,e,nd⟩ := (standard ℓ g).1
    let w := stdWeil g ℓ
    have build (T : (Fin (2*g) → ZMod ℓ) →ₗ[ZMod ℓ] (Fin (2*g) → ZMod ℓ))
        (ht : Function.Injective T) (hn : w (T P) (T Q) ≠ 0) :
        ∃ ω, IsWeilPairing g ℓ ω ∧ ω P Q = 1 := by
      let m := (w (T P) (T Q))⁻¹
      refine ⟨fun x y => m * w (T x) (T y), ⟨?_,?_,?_,?_,?_,?_⟩, inv_mul_cancel₀ hn⟩
      · intro x y z
        change m * w (T (x+y)) _ = _
        rw [map_add, show T x + T y = vAdd (T x) (T y) from rfl, show w = stdWeil g ℓ from rfl, a, mul_add]
      · intro t x y
        change m * w (T (t • x)) _ = _
        rw [map_smul, show t • T x = vSmul t (T x) from rfl]
        unfold w
        rw [b,mul_left_comm]
      · intro x y z
        change m * w _ (T (y+z)) = _
        unfold w
        rw [map_add, show T y + T z = vAdd (T y) (T z) from rfl,c,mul_add]
      · intro t x y
        change m * w _ (T (t • y)) = _
        unfold w
        rw [map_smul, show t • T y = vSmul t (T y) from rfl,d,mul_left_comm]
      · intro x
        exact (congrArg (m * ·) (e (T x))).trans (mul_zero _)
      · intro x hx
        obtain ⟨y,hy⟩ := nd (T x) (fun he => hx (ht (he.trans (map_zero T).symm)))
        obtain ⟨z,rfl⟩ := (Finite.injective_iff_surjective.mp ht) y
        exact ⟨z,mul_ne_zero (inv_ne_zero hn) hy⟩
    by_cases hz : w P Q = 0
    · let f : (Fin (2*g) → ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ :=
        { toFun := w P
          map_add' := c P
          map_smul' := fun t x => d t P x }
      obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
      change P i ≠ 0 at hi
      let U := Q - (Q i / P i) • P
      have hu : U ≠ 0 := by
        intro he
        refine one_ne_zero (h (-(Q i / P i)) 1 ?_).2
        change (-(Q i / P i)) • P + (1 : ZMod ℓ) • Q = 0
        rw [neg_smul,one_smul,add_comm,← sub_eq_add_neg]
        exact he
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
      change Q j - Q i / P i * P j ≠ 0 at hj
      let l : (Fin (2*g) → ZMod ℓ) →ₗ[ZMod ℓ] ZMod ℓ :=
        { toFun := fun x => x j - x i / P i * P j
          map_add' := by intro x y; simp only [Pi.add_apply]; ring
          map_smul' := by intro t x; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
      have lp : l P = 0 := by change P j - P i / P i * P j = 0; rw [div_self hi,one_mul,sub_self]
      let L := l - l R • f
      have lr : L R = 0 := by change l R - l R * stdWeil g ℓ P R = 0; rw [hr,mul_one,sub_self]
      have lq : L Q ≠ 0 := by change l Q - l R * w P Q ≠ 0; rw [hz,mul_zero,sub_zero]; exact hj
      have lP : L P = 0 := by change l P - l R * w P P = 0; unfold w; rw [lp,e,mul_zero,sub_zero]
      let T := LinearMap.id + L.smulRight R
      apply build T
      · intro x y he
        change x + L x • R = y + L y • R at he
        have hl := congrArg L he
        simp [lr] at hl
        rw [hl] at he
        exact add_right_cancel he
      · change w (P + L P • R) (Q + L Q • R) ≠ 0
        rw [lP,zero_smul,add_zero]
        change stdWeil g ℓ P (vAdd Q (vSmul (L Q) R)) ≠ 0
        unfold w at hz
        rw [c,d,hz,hr,mul_one,zero_add]
        exact lq
    · exact build LinearMap.id Function.injective_id hz
