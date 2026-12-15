import OMAStatements.S_mo_300649
import Mathlib

/-!
Use fourth roots of unity for the lines and compute the invariants directly.
Two eighth roots distinguish the fibers. Square roots give the twisting
changes of variables, and parity kills the Hasse coefficient.
-/

open OMA.S_mo_300649 WeierstrassCurve Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_300649.main := by
  intro k _ _ p _ _ hp
  have small (n : ℕ) (hn : 0 < n) (hlt : n < p) : (n : k) ≠ 0 :=
    fun h => hlt.not_ge (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff k p n).mp h))
  have h2 : (2 : k) ≠ 0 := by exact_mod_cast small 2 (by decide) (by omega)
  have h4 : (4 : k) ≠ 0 := by rw [show (4 : k) = 2 ^ 2 by ring]; exact pow_ne_zero _ h2
  have hm : (-1 : k) ≠ 1 := fun h => h2 (by linear_combination -h)
  have twist (a b q : k) (hq : q ≠ 0) :
      ∃ C : VariableChange k, C • (⟨0,0,0,a,b⟩ : WeierstrassCurve k) =
        ⟨0,0,0,a*q^2,b*q^3⟩ := by
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq q zero_lt_two
    have hz : z ≠ 0 := fun h => hq (by simp [h])
    refine ⟨⟨(Units.mk0 z hz)⁻¹, 0, 0, 0⟩, ?_⟩
    rw [variableChange_def]
    ext <;> simp <;> ring
  have je (W : WeierstrassCurve k) [W.IsElliptic] : W.j = W.c₄ ^ 3 / W.Δ := by
    rw [j, Units.val_inv_eq_inv_val, coe_Δ', div_eq_mul_inv, mul_comm]
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x y z t
    simp [h4]
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (show 0 < 4 by decide)
    have hz0 : z ≠ 0 := fun h => by simp [h] at hz
    obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) zero_lt_two
    have hi4 : i ^ 4 = 1 := by rw [show 4 = 2*2 by decide, pow_mul, hi]; ring
    have hir : IsPrimitiveRoot i 4 := by
      apply IsPrimitiveRoot.mk_of_lt i (by decide) hi4
      intro l hl hu e
      interval_cases l
      · rw [pow_one] at e
        exact hm (by simpa [e] using hi.symm)
      · exact hm (hi.symm.trans e)
      · have ei : i = 1 := by simpa [pow_succ i 3, e] using hi4
        exact hm (by simpa [ei] using hi.symm)
    let f : Fin 4 ↪ k := ⟨fun j => z * i ^ j.val,
      fun a b e => Fin.ext (hir.pow_inj a.isLt b.isLt (mul_left_cancel₀ hz0 e))⟩
    have hf (a : Fin 4) : f a ^ 4 = -1 := by
      change (z * i ^ a.val) ^ 4 = -1
      rw [mul_pow, hz, ← pow_mul, Nat.mul_comm, pow_mul, hi4, one_pow, mul_one]
    refine ⟨f, hf, ?_⟩
    intro a b s w
    simp only [mul_pow, hf]
    exact ⟨by ring, by ring, by ring⟩
  · intro z hz E
    have disc (u : k) : (E u).Δ = -1769472 * u ^ 4 * (u ^ 8 - 1) ^ 2 := by
      simp only [E, Δ, b₂, b₄, b₆, b₈]
      ring
    refine ⟨?_, ?_, disc, ?_, ?_⟩
    · intro u y t v
      dsimp only
      have half (a d : k) : (a+d)^4 - a^4 = d*(4*(a+d/2)^3+(a+d/2)*d^2) := by
        field_simp
        ring
      have h := half (z*v) (t-z*v)
      rw [add_sub_cancel, mul_pow, hz] at h
      have e := half (z*y) (u*(t-z*v))
      rw [mul_pow z, hz] at e
      linear_combination h + e
    · intro u t w s hs e
      dsimp only [E]
      unfold s at *
      field_simp
      linear_combination 16 * (u^9-u)^2 * e
    · intro hp3
      have h3 : (3 : k) ≠ 0 := by exact_mod_cast small 3 (by decide) (by omega)
      have hd : (1769472 : k) ≠ 0 := by
        rw [show (1769472 : k) = 2^16 * 3^3 by ring]
        exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
      have hj (u : k) (hu : u ≠ 0) (hv : u^8 ≠ 1) :
          ∃ h : (E u).IsElliptic, @WeierstrassCurve.j k _ (E u) h =
            -6912 * u^8 / (u^8-1)^2 := by
        have hn : (E u).Δ ≠ 0 := by
          rw [disc]
          exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero _ hu))
            (pow_ne_zero _ (sub_ne_zero.mpr hv))
        have he : (E u).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hn⟩
        refine ⟨he, ?_⟩
        rw [je, div_eq_div_iff hn (pow_ne_zero _ (sub_ne_zero.mpr hv)), disc]
        simp only [E, c₄, b₂, b₄]
        ring
      refine ⟨hj, ?_⟩
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : k) (show 0 < 8 by decide)
      obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (2 : k) (show 0 < 8 by decide)
      obtain ⟨ex, ax⟩ := hj x (fun h => by simp [h] at hx) (fun e => hm (hx.symm.trans e))
      have ht : (2 : k) ≠ 1 := fun h => one_ne_zero (by linear_combination h)
      obtain ⟨ey, ay⟩ := hj y (fun h => h2 (by simpa [h] using hy.symm)) (fun e => ht (hy.symm.trans e))
      refine ⟨x,y,ex,ey,?_⟩
      rw [ax, ay, hx, hy, Ne, div_eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hm))
        (pow_ne_zero _ (sub_ne_zero.mpr ht))]
      intro e
      apply mul_ne_zero (pow_ne_zero 8 h2) (pow_ne_zero 5 h3)
      linear_combination e
    · intro e u
      have h3 : (3 : k) = 0 := by simpa [e] using CharP.cast_eq_zero k p
      rw [disc]
      linear_combination -589824*u^4*(u^8-1)^2*h3
  · intro E W
    have disc (u : k) : (W u).Δ = 64 * (u^3-u)^6 := by
      simp only [W, Δ, b₂, b₄, b₆, b₈]
      ring
    refine ⟨disc, ?_, ?_⟩
    · intro u hu
      have hn : (W u).Δ ≠ 0 := by
        rw [disc, show (64 : k) = 2^6 by ring]
        exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ hu)
      have he : (W u).IsElliptic := ⟨isUnit_iff_ne_zero.mpr hn⟩
      refine ⟨he, ?_, ?_⟩
      · rw [je, div_eq_iff hn, disc]
        simp only [W, c₄, b₂, b₄]
        ring
      · simpa [E, W] using twist (-1) 0 _ hu
    · let n := (p-1)/2
      have eq : (X^3-X : Polynomial k)^n =
          expand k 2 ((X-1)^n) * X^n := by
        rw [map_pow, map_sub, map_one, expand_X, ← mul_pow]
        congr 1
        ring
      rw [eq]
      have e : p-1 = n+n := by unfold n; omega
      rw [e, coeff_mul_X_pow, coeff_expand zero_lt_two, if_neg (show ¬ 2 ∣ n by unfold n; omega)]
  · intro a b Q E W he
    have disc (u : k) : (W u).Δ = (Q.eval u)^6 * E.Δ := by
      simp only [W, E, Δ, b₂, b₄, b₆, b₈]
      ring
    refine ⟨disc, ?_, ?_⟩
    · intro u hu
      obtain ⟨C, hc⟩ := twist a b _ hu
      change C • E = W u at hc
      generalize W u = V at hc ⊢
      subst V
      exact ⟨inferInstance, variableChange_j _ _, C, rfl⟩
    · intro u x v w hv hw
      dsimp only [W]
      rw [mul_pow, mul_pow, hv, hw]
      ring
