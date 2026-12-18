import OMAStatements.S_mo_395050
import Mathlib

/-!
A terminating exponential determines its value (the coefficients satisfy a recursion). The
generator case of the compatibility is the Leibniz rule: from `[D_i, L a] = L (ad_i a)` the
Cauchy product of the two exponential sequences is an exponential sequence for `L a v`.
Forward: the local integrations agree on overlaps (induction over the generators), so they
glue to a unique global `R`, and (*) follows by induction over the generators.
Backward: an `R`-stable finite piece is stable under every `exp (t D_i)`; the coefficients of
the polynomial `t ↦ Σ t^n c_n` lie in the piece, so `D_i` preserves it, hence so does `diag`.
-/

open OMA.S_mo_395050 in
theorem OMA.solution : type_of% @OMA.S_mo_395050.main := by
  intro V 𝔤 I K _ _ _ _ _ O g x br Ad L diag D ad hgen hspan hscal hAd hL hpiece
  have hsum : ∀ (c : ℕ → V) (N M : ℕ), (∀ n ≥ N, c n = 0) → N ≤ M →
      ∑ n ∈ Finset.range M, c n = ∑ n ∈ Finset.range N, c n := by
    intro c N M hz hNM
    refine (Finset.sum_subset (Finset.range_subset_range.2 hNM) fun n _ hn => hz n ?_).symm
    simpa using hn
  have expUniq : ∀ (T : Module.End ℂ V) (v w w' : V), ExpAt T v w → ExpAt T v w' → w = w' := by
    intro T v w w' hw1 hw2
    obtain ⟨c, N, h0, hs, hz, hw⟩ := hw1
    obtain ⟨c', N', h0', hs', hz', hw'⟩ := hw2
    have hcc : ∀ n, c n = c' n := by
      intro n
      induction n with
      | zero => rw [h0, h0']
      | succ n ih =>
        have h1 := hs n
        have h2 := hs' n
        rw [ih, h2] at h1
        have hne : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
        exact (smul_right_injective V hne h1).symm
    rw [← hw, ← hw', ← hsum c N (N + N') hz (Nat.le_add_right _ _),
      ← hsum c' N' (N + N') hz' (Nat.le_add_left _ _)]
    exact Finset.sum_congr rfl fun n _ => hcc n
  have keyB : ∀ i (b b' : 𝔤 × 𝔤) (u w : V), ExpAt (ad i) b b' → ExpAt (D i) u w →
      ExpAt (D i) (L b u) (L b' w) := by
    intro i b b' u w hb hu
    obtain ⟨a, Na, ha0, has, haz, haw⟩ := hb
    obtain ⟨c, Nc, hc0, hcs, hcz, hcw⟩ := hu
    have comm : ∀ (p : 𝔤 × 𝔤) (v : V), D i (L p v) = L (ad i p) v + L p (D i v) := by
      intro p v
      have h : L (br (x i) p.1, br (x i) p.2) v = L (x i, x i) (L p v) - L p (L (x i, x i) v) :=
        hL (x i, x i) p v
      show L (x i, x i) (L p v) = L ((br (x i)).prodMap (br (x i)) p) v + L p (L (x i, x i) v)
      rw [LinearMap.prodMap_apply, h, sub_add_cancel]
    refine ⟨fun n => ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, L (a q.1) (c q.2), Na + Nc, ?_, ?_, ?_, ?_⟩
    · show ∑ q ∈ Finset.HasAntidiagonal.antidiagonal 0, L (a q.1) (c q.2) = L b u
      simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, ha0, hc0]
    · intro n
      show D i (∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, L (a q.1) (c q.2)) =
        ((n : ℂ) + 1) • ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), L (a q.1) (c q.2)
      have e1 : ∀ q : ℕ × ℕ, D i (L (a q.1) (c q.2)) =
          ((q.1 : ℂ) + 1) • L (a (q.1 + 1)) (c q.2) + ((q.2 : ℂ) + 1) • L (a q.1) (c (q.2 + 1)) := by
        intro q
        simp only [comm, has, hcs, map_smul, LinearMap.smul_apply]
      have e2 : ((n : ℂ) + 1) • ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), L (a q.1) (c q.2) =
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), (q.1 : ℂ) • L (a q.1) (c q.2) +
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), (q.2 : ℂ) • L (a q.1) (c q.2) := by
        rw [← Finset.sum_add_distrib, Finset.smul_sum]
        refine Finset.sum_congr rfl fun q hq => ?_
        have hq' : ((q.1 : ℂ) + q.2) = (n : ℂ) + 1 := by
          exact_mod_cast Finset.HasAntidiagonal.mem_antidiagonal.1 hq
        rw [← add_smul, hq']
      rw [e2, Finset.Nat.sum_antidiagonal_succ (f := fun q => (q.1 : ℂ) • L (a q.1) (c q.2)),
        Finset.Nat.sum_antidiagonal_succ' (f := fun q => (q.2 : ℂ) • L (a q.1) (c q.2)), map_sum]
      simp only [e1, Finset.sum_add_distrib, Nat.cast_zero, zero_smul, zero_add, Nat.cast_add,
        Nat.cast_one]
    · intro n hn
      show ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, L (a q.1) (c q.2) = 0
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      by_cases h : Na ≤ q.1
      · rw [haz q.1 h, map_zero, LinearMap.zero_apply]
      · rw [hcz q.2 (by omega), map_zero]
    · show ∑ n ∈ Finset.range (Na + Nc), ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, L (a q.1) (c q.2) = L b' w
      have h1 : ∑ n ∈ Finset.range (Na + Nc), ∑ q ∈ Finset.HasAntidiagonal.antidiagonal n, L (a q.1) (c q.2) =
          ∑ n ∈ Finset.range (Na + Nc), ∑ k ∈ Finset.range (n + 1), L (a k) (c (n - k)) :=
        Finset.sum_congr rfl fun n _ =>
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun j k => L (a j) (c k)) n
      have h2 : ∑ n ∈ Finset.range (Na + Nc), ∑ k ∈ Finset.range (n + 1), L (a k) (c (n - k)) =
          ∑ m ∈ Finset.range (Na + Nc), ∑ k ∈ Finset.range (Na + Nc - m), L (a m) (c k) :=
        Finset.sum_range_diag_flip (Na + Nc) (fun j k => L (a j) (c k))
      have h3 : ∀ m ∈ Finset.range (Na + Nc), ∑ k ∈ Finset.range (Na + Nc - m), L (a m) (c k) =
          L (a m) (∑ k ∈ Finset.range Nc, c k) := by
        intro m _
        by_cases hma : Na ≤ m
        · simp only [haz m hma, map_zero, LinearMap.zero_apply, Finset.sum_const_zero]
        · rw [← map_sum, hsum c Nc (Na + Nc - m) hcz (by omega)]
      rw [h1, h2, Finset.sum_congr rfl h3,
        hsum (fun m => L (a m) (∑ k ∈ Finset.range Nc, c k)) Na (Na + Nc) ?_
          (Nat.le_add_right _ _), ← LinearMap.sum_apply, ← map_sum, haw, hcw]
      intro m hm
      simp only [haz m hm, map_zero, LinearMap.zero_apply]
  constructor
  · intro hP
    choose rr hrreg hrexp using hpiece
    have agree : ∀ (W₁ : Submodule ℂ V) (h₁ : Piece diag W₁) (W₂ : Submodule ℂ V)
        (h₂ : Piece diag W₂) (k : K) (v : V) (hv₁ : v ∈ W₁) (hv₂ : v ∈ W₂),
        (rr W₁ h₁ k ⟨v, hv₁⟩).val = (rr W₂ h₂ k ⟨v, hv₂⟩).val := by
      intro W₁ h₁ W₂ h₂ k
      refine hgen (fun k => ∀ v hv₁ hv₂,
        (rr W₁ h₁ k ⟨v, hv₁⟩).val = (rr W₂ h₂ k ⟨v, hv₂⟩).val) ?_ ?_ k
      · intro v hv₁ hv₂
        rw [map_one, map_one]
        rfl
      · intro i k ih v hv₁ hv₂
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
        have e := ih v hv₁ hv₂
        refine expUniq (D i) _ _ _ (hrexp W₁ h₁ i _) ?_
        rw [e]
        exact hrexp W₂ h₂ i _
    choose PW hPW hvPW hwPW using hP
    let f : K → V → V := fun k v => (rr (PW v v) (hPW v v) k ⟨v, hvPW v v⟩).val
    have hf : ∀ (W : Submodule ℂ V) (hW : Piece diag W) k v (hv : v ∈ W),
        f k v = (rr W hW k ⟨v, hv⟩).val :=
      fun W hW k v hv => agree (PW v v) (hPW v v) W hW k v (hvPW v v) hv
    let R : K →* Module.End ℂ V :=
      { toFun := fun k =>
          { toFun := f k
            map_add' := fun v w => by
              rw [hf (PW v w) (hPW v w) k v (hvPW v w), hf (PW v w) (hPW v w) k w (hwPW v w),
                hf (PW v w) (hPW v w) k (v + w) ((PW v w).add_mem (hvPW v w) (hwPW v w))]
              exact congrArg Subtype.val
                (map_add (rr (PW v w) (hPW v w) k) ⟨v, hvPW v w⟩ ⟨w, hwPW v w⟩)
            map_smul' := fun t v => by
              rw [hf (PW v v) (hPW v v) k v (hvPW v v),
                hf (PW v v) (hPW v v) k (t • v) ((PW v v).smul_mem t (hvPW v v))]
              exact congrArg Subtype.val (map_smul (rr (PW v v) (hPW v v) k) t ⟨v, hvPW v v⟩) }
        map_one' := by
          refine LinearMap.ext fun v => ?_
          show (rr (PW v v) (hPW v v) 1 ⟨v, hvPW v v⟩).val = v
          rw [map_one]
          rfl
        map_mul' := fun k₁ k₂ => by
          refine LinearMap.ext fun v => ?_
          show f (k₁ * k₂) v = f k₁ (f k₂ v)
          have e : f k₁ (f k₂ v) =
              (rr (PW v v) (hPW v v) k₁ (rr (PW v v) (hPW v v) k₂ ⟨v, hvPW v v⟩)).val :=
            hf (PW v v) (hPW v v) k₁ _ (rr (PW v v) (hPW v v) k₂ ⟨v, hvPW v v⟩).prop
          rw [e]
          show (rr (PW v v) (hPW v v) (k₁ * k₂) ⟨v, hvPW v v⟩).val = _
          rw [map_mul]
          rfl }
    have Rexp : ∀ i v, ExpAt (D i) v (R (g i) v) := fun i v =>
      hrexp (PW v v) (hPW v v) i ⟨v, hvPW v v⟩
    have hgenc : ∀ i b u, R (g i) (L b u) = L (Ad (g i) b) (R (g i) u) := fun i b u =>
      expUniq (D i) (L b u) _ _ (Rexp i (L b u)) (keyB i b _ u _ (hAd i b) (Rexp i u))
    refine ⟨R, ⟨⟨?_, Rexp, ?_⟩, ?_⟩, ?_⟩
    · intro v l
      exact hrreg (PW v v) (hPW v v) ⟨v, hvPW v v⟩ (l.comp (PW v v).subtype)
    · intro v w
      refine ⟨PW v w, (hPW v w).1, hvPW v w, hwPW v w, fun k u hu => ?_⟩
      show f k u ∈ PW v w
      rw [hf (PW v w) (hPW v w) k u hu]
      exact (rr (PW v w) (hPW v w) k ⟨u, hu⟩).prop
    · intro k
      refine hgen (fun k => ∀ a v, R k (L a v) = L (Ad k a) (R k v)) ?_ ?_ k
      · intro a v
        rw [map_one, map_one]
        rfl
      · intro i k ih a v
        rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply,
          ih, hgenc]
    · rintro R' ⟨⟨-, hR'exp, -⟩, -⟩
      have hg : ∀ i, R' (g i) = R (g i) := fun i => LinearMap.ext fun v =>
        expUniq (D i) v _ _ (hR'exp i v) (Rexp i v)
      refine MonoidHom.ext fun k => ?_
      refine hgen (fun k => R' k = R k) ?_ ?_ k
      · rw [map_one, map_one]
      · intro i k ih
        rw [map_mul, map_mul, ih, hg i]
  · rintro ⟨R, ⟨⟨-, hRexp, hRstab⟩, -⟩, -⟩
    intro v w
    obtain ⟨W, hWfd, hvW, hwW, hWst⟩ := hRstab v w
    have hDi : ∀ i, ∀ u ∈ W, D i u ∈ W := by
      intro i u hu
      obtain ⟨c, N, h0, hs, hz, hw⟩ := hRexp i u
      have hmem : ∀ t : ℂ, ∑ n ∈ Finset.range N, t ^ n • c n ∈ W := by
        intro t
        obtain ⟨j, hj⟩ := hscal i t
        have hDj : ∀ v, D j v = t • D i v := by
          intro v
          show L (x j, x j) v = t • L (x i, x i) v
          rw [hj]
          show L (t • (x i, x i)) v = t • L (x i, x i) v
          rw [map_smul, LinearMap.smul_apply]
        have hE : ExpAt (D j) u (∑ n ∈ Finset.range N, t ^ n • c n) := by
          refine ⟨fun n => t ^ n • c n, N, ?_, ?_, ?_, rfl⟩
          · show t ^ 0 • c 0 = u
            rw [pow_zero, one_smul, h0]
          · intro n
            show D j (t ^ n • c n) = ((n : ℂ) + 1) • (t ^ (n + 1) • c (n + 1))
            rw [hDj, map_smul, hs n]
            simp only [smul_smul]
            congr 1
            ring
          · intro n hn
            show t ^ n • c n = 0
            rw [hz n hn, smul_zero]
        rw [← expUniq (D j) u _ _ (hRexp j u) hE]
        exact hWst (g j) u hu
      have hc1 : c 1 ∈ W := by
        by_cases hN : N ≤ 1
        · rw [hz 1 hN]
          exact W.zero_mem
        rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
        intro φ
        let ψ : V →ₗ[ℂ] ℂ := φ.comp W.mkQ
        have hψ : ∀ t : ℂ, ∑ n ∈ Finset.range N, t ^ n * ψ (c n) = 0 := by
          intro t
          have h1 : ψ (∑ n ∈ Finset.range N, t ^ n • c n) = 0 := by
            show φ (W.mkQ _) = 0
            rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).2 (hmem t), map_zero]
          rw [map_sum] at h1
          simpa only [map_smul, smul_eq_mul] using h1
        let P : Polynomial ℂ :=
          ∑ n ∈ Finset.range N, Polynomial.C (ψ (c n)) * Polynomial.X ^ n
        have hP : P = 0 := by
          refine Polynomial.funext fun t => ?_
          simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
          rw [← hψ t]
          exact Finset.sum_congr rfl fun n _ => mul_comm _ _
        have h3 := congrArg (fun p => Polynomial.coeff p 1) hP
        simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
          Polynomial.coeff_zero, Finset.sum_ite_eq, Finset.mem_range] at h3
        rw [if_pos (by omega)] at h3
        exact h3
      have hDu : D i u = c 1 := by
        have := hs 0
        rw [h0] at this
        simpa using this
      rw [hDu]
      exact hc1
    have hdiag : ∀ y : 𝔤, ∀ u ∈ W, diag y u ∈ W := by
      intro y
      have hy : y ∈ Submodule.span ℂ (Set.range x) := by
        rw [hspan]
        exact Submodule.mem_top
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        exact hDi i
      | zero =>
        intro u _
        show L 0 u ∈ W
        rw [map_zero, LinearMap.zero_apply]
        exact W.zero_mem
      | add z z' _ _ hz hz' =>
        intro u hu
        show L ((z, z) + (z', z')) u ∈ W
        rw [map_add, LinearMap.add_apply]
        exact W.add_mem (hz u hu) (hz' u hu)
      | smul t z _ hz =>
        intro u hu
        show L (t • (z, z)) u ∈ W
        rw [map_smul, LinearMap.smul_apply]
        exact W.smul_mem t (hz u hu)
    exact ⟨W, ⟨hWfd, fun y u hu => hdiag y u hu⟩, hvW, hwW⟩
