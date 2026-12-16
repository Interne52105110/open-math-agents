import OMAStatements.S_mo_433126
import Mathlib

/-!
Invert X times a power of 1-X. The reciprocal of 1 minus this inverse
is the Fuss series. Induct on degree and then exponent for its coefficients.
Express the map series as short linear combinations of its powers.
-/

set_option maxHeartbeats 4000000 in
open OMA.S_mo_433126 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_mo_433126.main := by
  classical
  have bn (n k : ℕ) : binom n k = n.choose k := by
    induction n generalizing k with
    | zero => cases k <;> rfl
    | succ n ih =>
      cases k with
      | zero => rfl
      | succ k => rw [binom, ih, ih, Nat.choose_succ_succ]
  have sn (n : ℕ) (f : FPS) : sumNat n f = ∑ i ∈ Finset.range n, f i := by
    induction n with
    | zero => simp [sumNat]
    | succ n ih => rw [sumNat, ih, Finset.sum_range_succ]
  let seq : PowerSeries ℤ → FPS := fun f n => coeff n f
  have ms (f : PowerSeries ℤ) : mk (seq f) = f := by
    apply PowerSeries.ext
    intro n
    rw [coeff_mk]
  have eq (f g : FPS) : FPSEq f g ↔ mk f = mk g :=
    ⟨fun h => congrArg mk (funext h), fun h n => by simpa only [coeff_mk] using congrArg (coeff n) h⟩
  have one : mk (fpsConst 1) = (1 : PowerSeries ℤ) := by
    apply PowerSeries.ext
    intro n
    rw [coeff_mk, coeff_one]
    cases n <;> rfl
  have xx : mk fpsX = X := by
    apply PowerSeries.ext
    intro n
    rw [coeff_mk, coeff_X]
    cases n with
    | zero => rfl
    | succ n => cases n <;> rfl
  have add (f g : FPS) : mk (fpsAdd f g) = mk f + mk g := by
    apply PowerSeries.ext
    intro n
    rw [map_add]
    rfl
  have sub (f g : FPS) : mk (fpsSub f g) = mk f - mk g := by
    apply PowerSeries.ext
    intro n
    rw [map_sub]
    rfl
  have scale (c : ℤ) (f : FPS) : mk (fpsScale c f) = C c * mk f := by
    apply PowerSeries.ext
    intro n
    rw [coeff_C_mul]
    rfl
  have shift (f : FPS) : mk (fpsShift f) = X * mk f := by
    apply PowerSeries.ext
    rintro (_|n)
    · simp [coeff_mk, fpsShift]
    · simp [coeff_succ_X_mul, fpsShift]
  have mul (f g : FPS) : mk (fpsMul f g) = mk f * mk g := by
    apply PowerSeries.ext
    intro n
    rw [coeff_mk, fpsMul, sn, coeff_mul]
    simp only [coeff_mk]
    exact (Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f i * g j) n).symm
  have pw (f : FPS) (p : ℕ) : mk (fpsPow f p) = mk f ^ p := by
    induction p with
    | zero => rw [fpsPow, one, pow_zero]
    | succ p ih => rw [fpsPow, mul, ih, pow_succ]
  have inv (k : ℕ) :
      ∃ U : PowerSeries ℤ, constantCoeff U = 0 ∧ U * (1-U)^k = X ∧
        ∀ V W : PowerSeries ℤ, constantCoeff V = 0 → constantCoeff W = 0 →
          V * (1-V)^k = W * (1-W)^k → V = W := by
    clear bn sn ms eq one xx add sub scale shift mul pw seq
    let P : PowerSeries ℤ := X * (1-X)^k
    have h0 : constantCoeff P = 0 := by simp [P]
    have h1 : IsUnit (coeff 1 P) := by
      rw [show P = X * (1-X)^k from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply]
      simp
    let U := substInvOfIsUnit P h1
    have hu : constantCoeff U = 0 := constantCoeff_substInvOfIsUnit P h1
    have ev (V : PowerSeries ℤ) (hv : constantCoeff V = 0) :
        P.subst V = V * (1-V)^k := by
      have hv' := HasSubst.of_constantCoeff_zero' hv
      unfold P
      rw [subst_mul hv', subst_pow hv', subst_sub hv', subst_X hv',
        ← coe_substAlgHom hv', map_one]
    refine ⟨U, hu, (ev U hu).symm.trans (subst_substInvOfIsUnit_right P h0 h1), ?_⟩
    have back (V : PowerSeries ℤ) (hv : constantCoeff V = 0) :
        U.subst (P.subst V) = V := by
      have hv' := HasSubst.of_constantCoeff_zero' hv
      rw [← subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' h0) hv' U,
        show U.subst P = X from subst_substInvOfIsUnit_left P h0 h1, subst_X hv']
    intro V W hv hw h
    rw [← ev V hv, ← ev W hw] at h
    exact (back V hv).symm.trans ((congrArg (fun z => U.subst z) h).trans (back W hw))
  have fuss (k : ℕ) : ∃ F : PowerSeries ℤ, F = 1 + X * F^(k+1) := by
    clear bn sn ms eq one xx add sub scale shift mul pw seq
    obtain ⟨U,h0,hu,_⟩ := inv k
    have unit : IsUnit (1-U) := isUnit_iff_constantCoeff.mpr (by simp [h0])
    obtain ⟨F,hF⟩ := unit.exists_right_inv
    refine ⟨F, ?_⟩
    rw [← hu, pow_succ, ← mul_assoc, mul_assoc U, ← mul_pow, hF, one_pow]
    linear_combination hF
  have ran (r : ℕ) (hr : 1 ≤ r) (F : PowerSeries ℤ) (hf : F = 1 + X * F^r)
      (n p : ℕ) :
      ((p+r*n : ℕ) : ℤ) * coeff n (F^p) = p * ((p+r*n).choose n : ℤ) := by
    clear bn sn ms eq one xx add sub scale shift mul pw seq
    induction n generalizing p with
    | zero =>
      have h : constantCoeff F = 1 := by
        simpa using congrArg constantCoeff hf
      simp [coeff_zero_eq_constantCoeff_apply, h]
    | succ n ih =>
      induction p with
      | zero => simp [coeff_one]
      | succ p hp =>
        have recu : F^(p+1) = F^p + X * F^(p+r) := by
          rw [pow_succ, pow_add]
          linear_combination F^p * hf
        rw [recu, map_add, coeff_succ_X_mul]
        let N := p+r*(n+1)
        have hN : (N : ℤ) ≠ 0 := by unfold N; positivity
        have h := ih (p+r)
        rw [show p+r+r*n = N by unfold N; ring] at h
        rw [show p.succ+r*(n+1) = N+1 by unfold N; omega, Nat.choose_succ_succ']
        have hc := congrArg (Nat.cast : ℕ → ℤ) (Nat.add_one_mul_choose_eq N n)
        rw [Nat.choose_succ_succ'] at hc
        have hp' : (N : ℤ) * coeff (n+1) (F^p) = p * (N.choose (n+1) : ℤ) := hp
        push_cast at hc h ⊢
        apply mul_left_cancel₀ hN
        have e : (N : ℤ) = p + r*((n : ℤ)+1) := by simp [N]
        linear_combination ((N : ℤ)+1) * hp' + ((N : ℤ)+1) * h +
          r * hc - (N.choose n + N.choose (n+1) : ℤ) * e
  have short (r : ℕ) (hr : 1 ≤ r) (F : PowerSeries ℤ) (hf : F = 1 + X * F^r)
      (n p : ℕ) :
      ((p : ℤ)+r*n+1-n) * coeff n (F^(p+1)) =
        (p+1 : ℤ) * ((p+r*n).choose n : ℤ) := by
    clear bn sn ms eq one xx add sub scale shift mul pw seq
    have h := ran r hr F hf n (p+1)
    have hc := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq (p+r*n) n)
    have hn : n ≤ p+r*n+1 := by nlinarith
    rw [show p+1+r*n = p+r*n+1 by omega] at h
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn] at hc
    push_cast at h hc
    apply mul_left_cancel₀ (show (p : ℤ)+r*n+1 ≠ 0 by positivity)
    linear_combination ((p : ℤ)+r*n+1-n) * h - ((p : ℤ)+1)*hc
  constructor
  · rintro (_|k) hr
    · omega
    obtain ⟨F,hF⟩ := fuss k
    refine ⟨seq F, ?_, ?_, ?_⟩
    · rw [eq, add, one, shift, pw, ms]; exact hF
    · intro G hG
      rw [eq, add, one, shift, pw] at hG
      rw [eq, ms]
      apply PowerSeries.ext
      intro n
      have h := (ran _ hr _ hG n 1).trans (ran _ hr _ hF n 1).symm
      rw [pow_one, pow_one] at h
      exact mul_left_cancel₀ (by positivity) h
    · intro p n
      rw [bn, show fpsPow (seq F) p n = coeff n (F^p) by
        have hh := pw (seq F) p
        rw [ms] at hh
        rw [← hh, coeff_mk]]
      exact ran _ hr F hF n p
  have adj (a n : ℕ) (ha : n ≤ a+1) :
      (a.choose n : ℤ) * (a+1 : ℤ) = ((a+1).choose n : ℤ) * (a+1-n : ℤ) := by
    have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_mul_succ_eq a n)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha] at h
    push_cast at h
    exact h
  have aux (k : ℕ) (F : PowerSeries ℤ) (hf : F = 1 + X * F^(k+1)) :
      let u := X * F^k
      u * (1-u)^k = X ∧ u^2 * F = u * (F-1) := by
    intro u
    have h : F * (1-u) = 1 := by
      unfold u
      rw [pow_succ] at hf
      linear_combination hf
    constructor
    · unfold u at *
      rw [mul_assoc, ← mul_pow, h, one_pow, mul_one]
    · linear_combination -u * h
  have unique (k : ℕ) (u : PowerSeries ℤ) (h0 : constantCoeff u = 0)
      (hu : u * (1-u)^k = X) (v : FPS) (hv : v 0 = 0)
      (he : FPSEq (fpsMul v (fpsPow (fpsSub (fpsConst 1) v) k)) fpsX) :
      FPSEq v (seq u) := by
    rw [eq, ms]
    rw [eq, mul, pw, sub, one, xx] at he
    exact (inv k).choose_spec.2.2 _ _ hv h0 (he.trans hu.symm)
  constructor
  · obtain ⟨F,hF⟩ := fuss 1
    let T := rescale (3 : ℤ) F
    have ht : T = 1 + X * (3 * T^2) := by
      have h := congrArg (rescale (3 : ℤ)) hF
      rw [map_add, map_one, map_mul, rescale_X, map_pow] at h
      norm_num at h
      unfold T
      linear_combination h
    let M := T - X * T^3
    have hm : 3*M = 4*T-T^2 := by
      unfold M
      linear_combination T * ht
    have cm (n : ℕ) :
        (((n+1)*(n+2) : ℕ) : ℤ) * seq M n = 2*3^n*(binom (2*n) n : ℤ) := by
      have e : 3 * coeff n M = 4 * coeff n T - coeff n (T^2) := by
        have h := congrArg (coeff n) hm
        simp only [map_sub] at h
        rw [show (3 : PowerSeries ℤ) = C 3 by norm_num,
          show (4 : PowerSeries ℤ) = C 4 by norm_num, coeff_C_mul, coeff_C_mul] at h
        exact h
      unfold T at e
      rw [← map_pow, coeff_rescale, coeff_rescale] at e
      have a := short 2 (by decide) F hF n 0
      have b := short 2 (by decide) F hF n 1
      have c := adj (2*n) n (by omega)
      norm_num [add_comm 1 (2*n)] at a b c
      unfold seq
      rw [bn]
      push_cast
      apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
      linear_combination ((n : ℤ)+1)*(n+2)*e + 4*3^n*(n+2)*a -
        3^n*(n+1)*b + 2*3^n*c
    refine ⟨seq T, seq M, ?_, ?_, cm, ?_, ?_⟩
    · rw [eq, add, one, shift, scale, pw, ms]
      norm_num
      exact ht
    · rw [eq, scale, ms, sub, scale, pw, ms]
      norm_num
      exact hm
    · clear ht hm hF adj unique aux short ran fuss inv pw mul shift scale sub add xx one eq ms bn
      let step (n : ℕ) (g : FPS2) (k : ℕ) :=
        (match k with
         | 0 => (0 : ℤ)
         | q+1 => sumNat (n+1) fun i =>
             sumNat (q+1) fun j => g i j * g (n-i) (q-j)) +
        sumNat (2*n+1-k) (fun j => g n (k+j))
      let m : FPS2 := fun t => Nat.strongRecOn (motive := fun _ => FPS) t (fun n ih =>
        match n with
        | 0 => fpsConst 1
        | a+1 => fun k => match k with
          | 0 => 0
          | b+1 => step a (fun i => if h : i < a+1 then ih i h else fun _ => 0) b)
      have sumeq (l : ℕ) (f g : FPS) (h : ∀ i, i < l → f i = g i) :
          sumNat l f = sumNat l g := by
        rw [sn,sn]
        exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)
      have se (n k : ℕ) (f g : FPS2) (h : ∀ i, i ≤ n → f i = g i) :
          step n f k = step n g k := by
        unfold step
        rw [h n le_rfl]
        congr 1
        cases k with
        | zero => rfl
        | succ k =>
          apply sumeq
          intro i hi
          rw [h i (by omega), h (n-i) (by omega)]
      have mz : m 0 = fpsConst 1 := by unfold m; rw [Nat.strongRecOn_eq]
      have m0 (n : ℕ) : m (n+1) 0 = 0 := by unfold m; rw [Nat.strongRecOn_eq]
      have mr (n k : ℕ) : m (n+1) (k+1) = step n m k := by
        unfold m
        rw [Nat.strongRecOn_eq]
        apply se
        intro i hi
        simp only [dif_pos (show i < n+1 by omega)]
      refine ⟨m, ⟨?_, by simp [mz, fpsConst], m0, mr⟩, ?_, ?_⟩
      · intro n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          cases n with
          | zero =>
            rintro (_|k) hk
            · omega
            simp [mz, fpsConst]
          | succ n =>
            rintro (_|k) hk
            · exact m0 n
            rw [mr]
            unfold step
            rw [show 2*n+1-k = 0 by omega, sumNat, add_zero]
            cases k with
            | zero => omega
            | succ k =>
              simp only [sn]
              apply Finset.sum_eq_zero
              intro i hi
              apply Finset.sum_eq_zero
              intro j hj
              simp only [Finset.mem_range] at hi hj
              by_cases e : 2*i < j
              · rw [ih i hi j e, zero_mul]
              · rw [ih (n-i) (by omega) (k-j) (by omega), mul_zero]
      · rintro g ⟨bound,gz,g0,gr⟩ n
        induction n using Nat.strong_induction_on with
        | h n ih =>
          cases n with
          | zero =>
            rintro (_|k)
            · simp [gz,mz,fpsConst]
            simp [bound 0 (k+1) (by omega),mz,fpsConst]
          | succ n =>
            rintro (_|k)
            · rw [g0,m0]
            rw [gr,mr]
            exact se n k g m fun i hi => funext (ih i (by omega))
      · intro n hn
        apply mul_left_cancel₀ (show (((n+1)*(n+2) : ℕ) : ℤ) ≠ 0 by positivity)
        rw [cm]
        interval_cases n <;> norm_num [catalyticTotal, sumNat, mr, m0, mz, fpsConst, step, binom]
    · obtain ⟨G,hG⟩ := fuss 2
      let u := X * G^2
      let B := 2*u - 3*u^2
      have hu : constantCoeff u = 0 := by simp [u]
      have ue := (aux 2 G hG).1
      refine ⟨seq u, seq B, by simpa only [seq, coeff_zero_eq_constantCoeff_apply] using hu, ?_, unique 2 u hu ue, ?_, ?_, ?_⟩
      · rw [eq, mul, pw, sub, one, ms, xx]; exact ue
      · rw [eq, sub, scale, scale, pw, ms, ms]
        norm_num [B]
      · rintro (_|n) hn
        · omega
        have eb : B = X * (3*G - G^2) := by
          unfold B u
          change G = 1 + X * G^3 at hG
          linear_combination 3*X*G*hG
        unfold seq
        rw [eb, coeff_succ_X_mul, map_sub, show (3 : PowerSeries ℤ) = C 3 by norm_num,
          coeff_C_mul, bn, show 3*(n+1)-3 = 3*n by omega, Nat.add_sub_cancel,
          show 2*(n+1)-1 = 2*n+1 by omega]
        have a := short 3 (by decide) G hG n 0
        have b := short 3 (by decide) G hG n 1
        have c := adj (3*n) n (by omega)
        norm_num [add_comm 1 (3*n)] at a b c
        push_cast
        apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by decide)
        linear_combination 6*(n+1)*a - (2*n+1)*b + 2*c
      · clear adj unique aux short ran fuss cm hm hF sub scale mul xx bn
        let z := X * M^2
        have hz : constantCoeff z = 0 := by simp [z]
        have hs := HasSubst.of_constantCoeff_zero' hz
        let L : PowerSeries ℤ →ₐ[ℤ] PowerSeries ℤ := substAlgHom hs
        have lx : L X = z := substAlgHom_X hs
        have ev : mk (fpsComp (seq B) (fpsShift (fpsPow (seq M) 2))) = L B := by
          apply PowerSeries.ext
          intro n
          rw [coeff_mk, fpsComp, sn]
          unfold L
          rw [coe_substAlgHom]
          rw [coeff_subst' hs]
          rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n+1))]
          · apply Finset.sum_congr rfl
            intro i _
            have h := pw (fpsShift (fpsPow (seq M) 2)) i
            rw [shift, pw (seq M), ms] at h
            rw [← coeff_mk n (fpsPow _ i), h]
            exact (smul_eq_mul _ _).symm
          · intro i hi
            apply Finset.mem_range.mpr
            by_contra! h
            have he := X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd (X_dvd_iff.mpr hz) i) n h
            exact hi (by simp [he])
        let v := X*T^2
        have tv : T = 1+3*v := by unfold v; linear_combination ht
        have mv : M = T*(1-v) := by unfold M v; ring
        have lu : L u = v := by
          apply (inv 2).choose_spec.2.2
          · unfold u
            rw [map_mul, lx, map_mul, hz, zero_mul]
          · simp [v]
          · have h := congrArg L (show u*(1-u)^2 = X from ue)
            rw [map_mul, map_pow, map_sub, map_one, lx] at h
            rw [h]
            unfold z
            rw [mv, mul_pow, ← mul_assoc]
        rw [eq, ms, add, one, ev]
        unfold B
        rw [map_sub, map_mul L 2 u, map_mul L 3 (u^2), map_pow L u, lu,
          map_ofNat, map_ofNat, mv, tv]
        ring
  · obtain ⟨G,hG⟩ := fuss 3
    let u := X * G^3
    let B := u - 2*u^2
    have hu : constantCoeff u = 0 := by simp [u]
    have ue := (aux 3 G hG).1
    refine ⟨seq u, seq B, by simpa only [seq, coeff_zero_eq_constantCoeff_apply] using hu, ?_, unique 3 u hu ue, ?_, ?_⟩
    · rw [eq, mul, pw, sub, one, ms, xx]; exact ue
    · rw [eq, sub, scale, pw, ms, ms]
      norm_num [B]
    · intro n
      have eb : B = X * (2*G^2 - G^3) := by
        unfold B u
        change G = 1 + X * G^4 at hG
        linear_combination 2*X*G^2*hG
      unfold seq
      rw [eb, coeff_succ_X_mul, map_sub, show (2 : PowerSeries ℤ) = C 2 by norm_num,
        coeff_C_mul, bn]
      have a := short 4 (by decide) G hG n 1
      have b := short 4 (by decide) G hG n 2
      have c := adj (4*n+1) n (by omega)
      rw [show 4*n+1+1 = 2+4*n by omega] at c
      norm_num [add_comm 1 (4*n)] at a b c
      push_cast
      apply mul_left_cancel₀ (show (3 : ℤ) ≠ 0 by decide)
      linear_combination 6*(n+1)*a - (3*n+2)*b + 3*c
