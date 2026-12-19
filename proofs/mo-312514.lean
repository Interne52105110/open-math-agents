import OMAStatements.S_mo_312514
import Mathlib

/-!
Use the derivative criterion for simple factors and compose the factorization
of a difference of powers at the two exceptional fibers. The third root of
unity yields a simple zero of the final difference.
-/

open OMA.S_mo_312514 Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_312514.main := by
  intro K _ _ _ _ n hn
  have pos : 0 < n := by omega
  have kn : (n:K) ≠ 0 := by exact_mod_cast pos.ne'
  have simple (P : K[X]) (r : K) (h : P.eval r = 0) (hd : P.derivative.eval r ≠ 0) :
      ∃ U, P = (X-C r)*U ∧ U.eval r ≠ 0 := by
    obtain ⟨U,e⟩ := dvd_iff_isRoot.mpr (show IsRoot P r from h)
    refine ⟨U,e,?_⟩
    rw [e] at hd
    simpa [derivative_mul] using hd
  have power (u : K) (hu : u ≠ 0) :
      ∃ U : K[X], X^n-C (u^n) = (X-C u)*U ∧ U.eval u ≠ 0 := by
    apply simple
    · simp
    · rw [derivative_sub,derivative_C,sub_zero,derivative_X_pow,eval_mul,eval_C,eval_pow,eval_X]
      exact mul_ne_zero kn (pow_ne_zero _ hu)
  refine ⟨?_,?_,?_⟩
  · intro η h
    obtain ⟨U,e,w⟩ := power η (by intro z; rw [z,zero_pow pos.ne'] at h; exact zero_ne_one h)
    rw [h,map_one] at e
    exact ⟨U,e.symm,w⟩
  · have : NeZero n := ⟨pos.ne'⟩
    obtain ⟨z,h⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K n
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (coord (z^1) (z^2)) pos
    have root (i : ℕ) : (z^i)^n = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul,h.pow_eq_one,one_pow]
    have ne (i j : ℕ) (hi : i < n) (hj : j < n) (e : i ≠ j) : z^i ≠ z^j :=
      fun g => e (h.pow_inj hi hj g)
    have no (i : ℕ) (hi : i < n) (e : i ≠ 0) : z^i ≠ 1 := by simpa using ne i 0 hi pos e
    exact ⟨_,_,_,b,root 1,root 2,root 3,no 1 (by omega) (by decide),
      no 2 (by omega) (by decide),no 3 (by omega) (by decide),
      ne 2 1 (by omega) (by omega) (by decide),ne 3 1 (by omega) (by omega) (by decide),
      ne 3 2 (by omega) (by omega) (by decide),hb⟩
  intro a d c b ha hd hc ha1 hd1 hc1 hda hca hcd hb
  let H := branchPoly n b
  have val (r : K) : H.eval r = (r^n+b)^n := by simp [H,branchPoly]
  have der (r : K) (hr : r ≠ 0) (hu : r^n+b ≠ 0) : H.derivative.eval r ≠ 0 := by
    simp [H,branchPoly,derivative_pow,kn,hr,hu]
  have un (t : K) (ht : t ≠ 1) (x : K) (e : coord a t * (x-1) = x-a) : x = t := by
    unfold coord at e
    field_simp [sub_ne_zero.mpr ht] at e
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (a-1)*(x-t) = 0 by linear_combination -e)).resolve_left
    exact sub_ne_zero.mpr ha1
  have bn : b ≠ 0 := by
    intro e
    rw [e,zero_pow pos.ne'] at hb
    exact div_ne_zero (sub_ne_zero.mpr hda) (sub_ne_zero.mpr hd1) hb.symm
  have ram (r : K) (e : H.eval r = 0 ∨ H.eval r = coord a d) (o : orderAt H r n) :
      orderAt H r n ∧ (n = 1 ∨ (n = n ∧ (H.eval r = 0 ∨ H.eval r = coord a d))) ∧
      ∀ x y : K, x^n + y^n = 1 → H.eval r * (x-1) = x-a →
        n / Nat.gcd n (if y = 0 then n else 1) = 1 := by
    refine ⟨o,Or.inr ⟨rfl,e⟩,?_⟩
    intro x y he g
    have xx : x^n = 1 := by
      rcases e with z|z
      · rw [z,zero_mul] at g
        rw [sub_eq_zero.mp g.symm,ha]
      · rw [z] at g
        rw [un d hd1 x g,hd]
    have yy : y = 0 := eq_zero_of_pow_eq_zero (n := n) (by linear_combination he - xx)
    simp [yy,Nat.div_self pos]
  refine ⟨?_,?_,by simp [zero_pow pos.ne'],?_,?_⟩
  · intro r
    by_cases hr : r = 0
    · subst r
      have e : H.eval 0 = b^n := by rw [val,zero_pow pos.ne',zero_add]
      obtain ⟨U,hU,w⟩ := power b bn
      refine ⟨n,ram 0 (Or.inr (e.trans hb)) ⟨U.comp (X^n+C b),?_,?_⟩⟩
      · rw [e,map_zero,sub_zero]
        have g := congrArg (fun P : K[X] => P.comp (X^n+C b)) hU
        rw [sub_comp,pow_comp,X_comp,C_comp,mul_comp,sub_comp,X_comp,C_comp,
          add_sub_cancel_right] at g
        exact g
      · simpa [eval_comp,zero_pow pos.ne'] using w
    by_cases hu : r^n+b = 0
    · have e : H.eval r = 0 := by rw [val,hu,zero_pow pos.ne']
      obtain ⟨U,hU,w⟩ := power r hr
      refine ⟨n,ram r (Or.inl e) ⟨U^n,?_,by simpa using pow_ne_zero n w⟩⟩
      rw [e,map_zero,sub_zero,← mul_pow,← hU,show r^n = -b by linear_combination hu,map_neg,sub_neg_eq_add]
      rfl
    obtain ⟨U,hU,w⟩ := simple (H-C (H.eval r)) r (by simp) (by simpa using der r hr hu)
    exact ⟨1,⟨U,by rw [pow_one]; exact hU,w⟩,Or.inl rfl,by simp⟩
  · intro s t h
    dsimp only
    by_cases ht : t = 0
    · subst t
      have sn : s ≠ 0 := h.resolve_right (not_not.mpr rfl)
      simp only [zero_pow pos.ne',zero_pow (Nat.mul_pos pos pos).ne',mul_zero,add_zero,zero_mul]
      refine ⟨Or.inl (pow_ne_zero _ (pow_ne_zero _ sn)),?_⟩
      intro x y e g
      have xx := sub_eq_zero.mp ((mul_eq_zero.mp g).resolve_left (pow_ne_zero _ (pow_ne_zero _ sn)))
      subst x
      simp at e
      simp [e]
    · refine ⟨Or.inr (pow_ne_zero _ ht),?_⟩
      intro x y _ g
      simp only [ht,false_iff]
      rintro ⟨rfl,_⟩
      rw [sub_self,mul_zero] at g
      exact mul_ne_zero (pow_ne_zero _ ht) (sub_ne_zero.mpr ha1.symm) g.symm
  · rw [Nat.gcd_eq_right (dvd_mul_left _ _),Nat.mul_div_cancel _ pos]
  · obtain ⟨u,eu⟩ := IsAlgClosed.exists_pow_nat_eq (coord a c) pos
    obtain ⟨r,er⟩ := IsAlgClosed.exists_pow_nat_eq (u-b) pos
    have ru : r^n+b = u := by rw [er,sub_add_cancel]
    have hr : r ≠ 0 := by
      intro z
      rw [z,zero_pow pos.ne',zero_add] at ru
      rw [← ru,hb] at eu
      apply hcd
      apply un d hd1
      rw [eu]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr hc1)
    have hu : u ≠ 0 := by
      intro z
      rw [z,zero_pow pos.ne'] at eu
      exact div_ne_zero (sub_ne_zero.mpr hca) (sub_ne_zero.mpr hc1) eu.symm
    have h := der r hr (ru.symm ▸ hu)
    have v : H.eval r = coord a c := by rw [val,ru,eu]
    have z : H.eval r - a = c*(H.eval r-1) := by
      rw [v]
      unfold coord
      field_simp [sub_ne_zero.mpr hc1]
      ring
    have w : H.eval r - 1 ≠ 0 := by
      intro e
      rw [e,mul_zero,sub_eq_zero.mp e] at z
      exact ha1 (sub_eq_zero.mp z).symm
    have cn : c^(n-1) ≠ 1 := by
      intro e
      rw [← Nat.sub_add_cancel pos, pow_succ,e,one_mul] at hc
      exact hc1 hc
    refine ⟨r,simple ((H-1)^n-(H-C a)^n) r ?_ ?_⟩
    · simp only [eval_sub,eval_pow,eval_one,eval_C,z,mul_pow,hc,one_mul,sub_self]
    · simp only [derivative_sub,derivative_pow,derivative_one,derivative_C,sub_zero,
        eval_sub,eval_pow,eval_mul,eval_C,eval_one,z,mul_pow]
      convert mul_ne_zero (mul_ne_zero (mul_ne_zero kn (pow_ne_zero (n-1) w)) h)
        (sub_ne_zero.mpr cn.symm) using 1
      ring
