import OMAStatements.S_mo_135173
import Mathlib

/-!
Extend the coordinate bracket bilinearly and check Jacobi on basis vectors.
Transport it by the given matrix, and differentiate the identity algebraically
to handle coboundaries. In dimension three the cyclic rows of a cocycle
form a symmetric matrix, giving an explicit primitive.
-/

set_option maxHeartbeats 1200000 in
open OMA.S_mo_135173 in
theorem OMA.solution : type_of% @OMA.S_mo_135173.main := by
  classical
  have fs {K : Type} [Field K] {n} (f : Fin n → K) : finSum f = ∑ i, f i := by
    induction n with
    | zero => simp [finSum]
    | succ n ih => rw [finSum, ih, Fin.sum_univ_castSucc]
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro K _ h2 n c hc
    let E (i : Fin n) : (Fin n → K) := Pi.single i 1
    let L (a : Fin n → (Fin n → K)) : (Fin n → K) →ₗ[K] (Fin n → K) :=
      ∑ i, (LinearMap.proj i : (Fin n → K) →ₗ[K] K).smulRight (a i)
    have leq (a : Fin n → (Fin n → K)) (x : (Fin n → K)) : L a x = ∑ i, x i • a i := by
      simp [L, LinearMap.sum_apply]
    have bas (a : Fin n → (Fin n → K)) (i : Fin n) : L a (E i) = a i := by
      rw [leq]
      simp [E, Pi.single_apply, ite_smul]
    have coord (a : Fin n → (Fin n → K)) (x : (Fin n → K)) (k : Fin n) :
        L a x k = ∑ i, x i * a i k := by
      simp [leq, Finset.sum_apply]
    let B : (Fin n → K) →ₗ[K] (Fin n → K) →ₗ[K] (Fin n → K) :=
      ∑ i, (LinearMap.proj i : (Fin n → K) →ₗ[K] K).smulRight (L (c i))
    have be (i : Fin n) : B (E i) = L (c i) := by
      simp [B, E, LinearMap.sum_apply, Pi.single_apply, ite_smul]
    have b1 (x : (Fin n → K)) (i : Fin n) : B x (E i) = L (fun j => c j i) x := by
      simp [B, LinearMap.sum_apply, leq (fun j => c j i), bas]
    have extend (f : (Fin n → K) → (Fin n → K)) (ha : ∀ x y, f (x + y) = f x + f y)
        (hs : ∀ (a : K) x, f (a • x) = a • f x) (hb : ∀ i, f (E i) = 0)
        (x : (Fin n → K)) : f x = 0 := by
      let F : (Fin n → K) →ₗ[K] (Fin n → K) := { toFun := f, map_add' := ha, map_smul' := hs }
      have idE : L E x = x := by
        funext k
        simp [coord, E, Pi.single_apply]
      change F x = 0
      have he (i) : F (E i) = 0 := hb i
      rw [← idE, leq, map_sum]
      simp [he]
    have sk (x y : (Fin n → K)) : B x y + B y x = 0 := by
      refine extend (fun a => B a y + B y a) ?_ ?_ ?_ x
      · intro a b
        simp only [map_add, LinearMap.add_apply]
        abel
      · intro a b
        simp only [map_smul, LinearMap.smul_apply, smul_add]
      intro i
      refine extend (fun b => B (E i) b + B b (E i)) ?_ ?_ ?_ y
      · intro a b
        simp only [map_add, LinearMap.add_apply]
        abel
      · intro a b
        simp only [map_smul, LinearMap.smul_apply, smul_add]
      intro j
      rw [be, be, bas, bas]
      exact funext (hc.1.2 i j)
    let J (x y z : (Fin n → K)) := B (B x y) z + B (B y z) x + B (B z x) y
    have extJ (y z : (Fin n → K)) (h : ∀ i, J (E i) y z = 0) (x : (Fin n → K)) : J x y z = 0 := by
      refine extend (fun a => J a y z) ?_ ?_ h x
      · intro a b
        simp only [J, map_add, LinearMap.add_apply]
        abel
      · intro a b
        simp only [J, map_smul, LinearMap.smul_apply, smul_add]
    have rot (x y z : (Fin n → K)) : J x y z = J y z x := by unfold J; abel
    have jac (x y z : (Fin n → K)) : J x y z = 0 := by
      apply extJ
      intro i
      rw [rot]
      apply extJ
      intro j
      rw [rot]
      apply extJ
      intro l
      funext k
      simp only [J, be, bas, b1, Pi.add_apply, Pi.zero_apply, coord]
      simpa only [jacobi, fs, Finset.sum_add_distrib] using hc.2 l i j k
    have alt (d : Fin n → Fin n → (Fin n → K)) (h : ∀ i j, d i j + d j i = 0) : IsAlt d := by
      refine ⟨?_, fun i j k => congrFun (h i j) k⟩
      intro i k
      have e : d i i k + d i i k = 0 := congrFun (h i i) k
      rw [← two_mul] at e
      exact (mul_eq_zero.mp e).resolve_left h2
    constructor
    · intro g t _ ht
      let d := glAct g t c
      have inv (x : (Fin n → K)) : L g (L t x) = x := by
        have h (i : Fin n) : L g (t i) = E i := by
          funext k
          have e := congrFun (congrFun ht i) k
          simpa [matMul, fs, coord, matId, E, Pi.single_apply, eq_comm] using e
        rw [leq t, map_sum]
        simp only [map_smul, h]
        rw [← leq E]
        funext k
        simp [coord, E, Pi.single_apply]
      have de (i j : Fin n) : d i j = L t (B (g i) (g j)) := by
        have bv : B (g i) (g j) = ∑ p, g i p • L (c p) (g j) := by
          simp [B, LinearMap.sum_apply]
        rw [bv, map_sum]
        have cl (p : Fin n) := leq (c p)
        simp only [map_smul, cl, map_sum]
        funext k
        simp only [d, glAct, fs, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coord,
          Finset.mul_sum, mul_assoc]
      have nest (i j l : Fin n) : L (fun r => d r l) (d i j) =
          L t (B (B (g i) (g j)) (g l)) := by
        have h (x : (Fin n → K)) : L (fun r => d r l) x = L t (B (L g x) (g l)) := by
          rw [leq (fun r => d r l)]
          simp only [de, leq g, map_sum, map_smul,
            LinearMap.sum_apply, LinearMap.smul_apply]
        rw [h, de, inv]
      refine ⟨alt d ?_, ?_⟩
      · intro i j
        rw [de, de, ← map_add, sk, map_zero]
      · intro i j l m
        have e := congrArg (L t) (jac (g i) (g j) (g l))
        unfold J at e
        rw [map_add, map_add, map_zero, ← nest, ← nest, ← nest] at e
        simpa only [jacobi, fs, Finset.sum_add_distrib, Pi.add_apply, Pi.zero_apply, coord, d] using congrFun e m
    · intro φ
      let d := ceCoboundary c φ
      let W (x y : (Fin n → K)) := B (L φ x) y + B x (L φ y) - L φ (B x y)
      have we (i j : Fin n) : d i j = W (E i) (E j) := by
        funext k
        simp only [W, bas, be, b1, Pi.sub_apply, Pi.add_apply, coord, d,
          ceCoboundary, fs, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have wl (x : (Fin n → K)) (l : Fin n) : L (fun r => d r l) x = W x (E l) := by
        have h : (∑ i, x i • E i) = x := by
          funext k
          simp [Finset.sum_apply, E, Pi.single_apply]
        have e : W (∑ i, x i • E i) (E l) = ∑ i, x i • W (E i) (E l) := by
          simp only [W, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
            smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        rw [h] at e
        rw [leq]
        simp only [we]
        exact e.symm
      let A (x y z : (Fin n → K)) := B (W x y) z + W (B x y) z
      have da (i j l : Fin n) : A (E i) (E j) (E l) =
          L (fun r => c r l) (d i j) + L (fun r => d r l) (c i j) := by
        unfold A
        rw [← we, b1, be, bas, wl (c i j)]
      refine ⟨alt d ?_, ?_⟩
      · intro i j
        rw [we, we]
        unfold W
        have h := congrArg (L φ) (sk (E i) (E j))
        rw [map_add, map_zero] at h
        rw [show B (L φ (E i)) (E j) = -B (E j) (L φ (E i)) from
              eq_neg_of_add_eq_zero_left (sk _ _),
            show B (L φ (E j)) (E i) = -B (E i) (L φ (E j)) from
              eq_neg_of_add_eq_zero_left (sk _ _), eq_neg_of_add_eq_zero_left h]
        abel
      · intro i j l m
        have dj (x y z : (Fin n → K)) : A x y z + A y z x + A z x y = 0 := by
          calc
            _ = J (L φ x) y z + J x (L φ y) z + J x y (L φ z) - L φ (J x y z) := by
              simp only [A, W, J, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
              abel
            _ = 0 := by simp [jac]
        have e := dj (E i) (E j) (E l)
        rw [da, da, da] at e
        simpa only [ceTwoCoboundary, fs, Pi.add_apply, Pi.zero_apply, d, coord, Finset.sum_add_distrib]
          using congrFun e m
  · intro K _ h2
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · intro i k
      fin_cases i <;> fin_cases k <;> rfl
    · intro i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [so3Law]
    · intro i j l m
      fin_cases i <;> fin_cases j <;> fin_cases l <;> fin_cases m <;>
        simp [jacobi, fs, Fin.sum_univ_three, so3Law]
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [OMA.S_mo_135173.killingForm, fs, Fin.sum_univ_three, so3Law] <;> ring
    · intro w hw
      let a := w 1 2
      let b := w 2 0
      let c := w 0 1
      let φ : Fin 3 → Fin 3 → K :=
        ![![(b 1 + c 2) / 2, -a 1 / 2, -a 2 / 2],
          ![-b 0 / 2, (a 0 + c 2) / 2, -b 2 / 2],
          ![-c 0 / 2, -c 1 / 2, (a 0 + b 1) / 2]]
      have e0 := hw.2 0 1 2 0
      have e1 := hw.2 0 1 2 1
      have e2 := hw.2 0 1 2 2
      simp only [ceTwoCoboundary, fs, Fin.sum_univ_three, so3Law, hw.1.1, zero_mul, mul_zero, mul_one, mul_neg, add_zero, zero_add] at e0 e1 e2
      have ab : b 0 = a 1 := by unfold a b; linear_combination e2
      have ac : c 0 = a 2 := by unfold a c; linear_combination -e1
      have bc : c 1 = b 2 := by unfold b c; linear_combination e0
      refine ⟨φ, ?_⟩
      have r (i j k) : w i j k = -w j i k := eq_neg_of_add_eq_zero_left (hw.1.2 i j k)
      change w 2 0 0 = w 1 2 1 at ab
      change w 0 1 0 = w 1 2 2 at ac
      change w 0 1 1 = w 2 0 2 at bc
      funext i j k
      fin_cases i <;> fin_cases j <;> fin_cases k <;>
        simp [ceCoboundary, fs, Fin.sum_univ_three, so3Law, φ, a, b, c,
          hw.1.1, r 0 2, r 1 0, r 2 1, ab, ac, bc] <;> field_simp <;> ring
  · intro X I op m C O cover irr ho dis
    have meet (i : I) : ∃ k, ∃ x, C k x ∧ O i x := by
      obtain ⟨x, hx⟩ := (ho i).1
      obtain ⟨k, hk⟩ := cover x
      exact ⟨k, x, hk, hx⟩
    choose f hf using meet
    refine ⟨f, ?_⟩
    intro i j h
    obtain ⟨x, _, a, b⟩ := irr (f j) _ _ (ho i).2 (ho j).2 (h ▸ hf i) (hf j)
    exact dis i j x a b
  · intro I m h
    choose f hf using h
    have cnt (n : ℕ) : Countable (I n) := (hf n).countable
    exact Countable.exists_injective_nat _
  · exact Countable.exists_injective_nat _
