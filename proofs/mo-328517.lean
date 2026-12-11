import OMAStatements.S_mo_328517
import Mathlib

/-!
The statement is false.  Let X be the Cantor space (lifted to the right universe) and H = l^2(X).
M is the algebra of diagonal operators (it equals its own commutant, so it is a von Neumann
algebra) and U is the star subalgebra of the diagonal operators whose eigenvalue at a point only
depends on finitely many coordinates of the point.  A vector of l^2(X) has countable support, so
some coordinate projection kills it: M has no separating vector.  A vector supported on a
countable dense subset of X separates U.  Finally U is dense in M for the pointwise topology:
given a diagonal operator A and finitely many vectors, most of their mass sits on a finite set F
of points; a locally constant function bounded by the norm of A agrees with the eigenvalues of A
on F.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_328517.main) := by
  intro hmain
  classical
  obtain ⟨X, φ, hφ⟩ : ∃ (X : Type _) (φ : X → ℕ → Bool), Function.Bijective φ :=
    ⟨ULift (ℕ → Bool), ULift.down, ULift.down_bijective⟩
  have hmain' := hmain (lp (fun _ : X => ℂ) 2)
  obtain ⟨e, he⟩ : ∃ e : X → ℂ → lp (fun _ : X => ℂ) 2, ∀ i c, e i c = lp.single 2 i c :=
    ⟨fun i c => lp.single 2 i c, fun _ _ => rfl⟩
  have he_self : ∀ i c, (e i c) i = c := fun i c => by
    rw [he]
    exact lp.single_apply_self (E := fun _ : X => ℂ) 2 i c
  have he_ne : ∀ i c j, j ≠ i → (e i c) j = 0 := fun i c j hj => by
    rw [he]
    exact lp.single_apply_ne (E := fun _ : X => ℂ) 2 i c hj
  have he_smul : ∀ i c, e i c = c • e i 1 := fun i c => by
    rw [he, he, ← lp.single_smul, smul_eq_mul, mul_one]
  have he_norm : ∀ i c, ‖e i c‖ = ‖c‖ := fun i c => by
    rw [he]
    exact lp.norm_single (E := fun _ : X => ℂ) zero_lt_two i c
  have hin1 : ∀ j (f : lp (fun _ : X => ℂ) 2), inner ℂ (e j 1) f = f j := fun j f => by
    rw [he, lp.inner_single_left]
    simp
  have hin2 : ∀ i c (f : lp (fun _ : X => ℂ) 2), f i = 0 → inner ℂ f (e i c) = 0 :=
    fun i c f hf => by
      rw [he, lp.inner_single_right, hf, inner_zero_left]
  have hin3 : ∀ i (f : lp (fun _ : X => ℂ) 2),
      inner ℂ f (e i 1) = (starRingEnd ℂ) (f i) := fun i f => by
    rw [he, lp.inner_single_right]
    simp
  have hsum : ∀ x : lp (fun _ : X => ℂ) 2, HasSum (fun i => e i (x i)) x := fun x => by
    have h := lp.hasSum_single (E := fun _ : X => ℂ) (ENNReal.ofNat_ne_top : (2 : ENNReal) ≠ ⊤) x
    have hfun : (fun i => e i (x i)) = fun i => lp.single 2 i (x i) :=
      funext fun i => he i (x i)
    rw [hfun]
    exact h
  -- diagonal operators with prescribed bounded eigenvalues
  have hD : ∀ (b : X → ℂ) (C : ℝ), 0 ≤ C → (∀ i, ‖b i‖ ≤ C) →
      ∃ T : lp (fun _ : X => ℂ) 2 →L[ℂ] lp (fun _ : X => ℂ) 2,
        (∀ (x : lp (fun _ : X => ℂ) 2) i, (T x) i = b i * x i) ∧ ‖T‖ ≤ C := by
    intro b C hC hb
    have hineq : ∀ (x : lp (fun _ : X => ℂ) 2) i, ‖b i * x i‖ ≤ ‖((C : ℂ) • x) i‖ := by
      intro x i
      show ‖b i * x i‖ ≤ ‖(C : ℂ) * x i‖
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right (hb i) (norm_nonneg _)
    have hmem : ∀ x : lp (fun _ : X => ℂ) 2, Memℓp (fun i => b i * x i) 2 :=
      fun x => (lp.memℓp ((C : ℂ) • x)).mono' (hineq x)
    obtain ⟨L, hL⟩ : ∃ L : lp (fun _ : X => ℂ) 2 →ₗ[ℂ] lp (fun _ : X => ℂ) 2,
        ∀ (x : lp (fun _ : X => ℂ) 2) i, (L x) i = b i * x i :=
      ⟨{ toFun := fun x => ⟨fun i => b i * x i, hmem x⟩
         map_add' := fun x y => lp.ext (funext fun i => mul_add (b i) (x i) (y i))
         map_smul' := fun c x => lp.ext (funext fun i => mul_left_comm (b i) c (x i)) },
        fun _ _ => rfl⟩
    have hbound : ∀ x : lp (fun _ : X => ℂ) 2, ‖L x‖ ≤ C * ‖x‖ := by
      intro x
      have h1 : ‖L x‖ ≤ ‖(C : ℂ) • x‖ :=
        lp.norm_mono two_ne_zero (fun i => by
          rw [hL]
          exact hineq x i)
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hC] at h1
      exact h1
    exact ⟨L.mkContinuous C hbound, fun x i => hL x i, LinearMap.mkContinuous_norm_le L hC hbound⟩
  obtain ⟨Md, hMd⟩ : ∃ Md : Set (lp (fun _ : X => ℂ) 2 →L[ℂ] lp (fun _ : X => ℂ) 2),
      ∀ A, A ∈ Md ↔ ∀ i c j, j ≠ i → (A (e i c)) j = 0 :=
    ⟨{A | ∀ i c j, j ≠ i → (A (e i c)) j = 0}, fun _ => Iff.rfl⟩
  have hdiag : ∀ A ∈ Md, ∀ (x : lp (fun _ : X => ℂ) 2) i, (A x) i = (A (e i 1)) i * x i := by
    intro A hA x i
    have h1 := (hsum x).mapL A
    have h2 := h1.mapL (lp.evalCLM ℂ (fun _ : X => ℂ) 2 i)
    have h2' : HasSum (fun j => (A (e j (x j))) i) ((A x) i) := h2
    have h3 : HasSum (fun j => (A (e j (x j))) i) ((A (e i (x i))) i) :=
      hasSum_single i (fun j hj => (hMd A).mp hA j (x j) i hj.symm)
    have h4 : (A x) i = (A (e i (x i))) i := h2'.unique h3
    rw [h4, he_smul i (x i), map_smul]
    show x i * (A (e i 1)) i = _
    exact mul_comm _ _
  have hadj : ∀ (A : lp (fun _ : X => ℂ) 2 →L[ℂ] lp (fun _ : X => ℂ) 2)
      (f : lp (fun _ : X => ℂ) 2) j, (star A f) j = inner ℂ (A (e j 1)) f := by
    intro A f j
    rw [← hin1 j (star A f), ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_right]
  have hstar : ∀ A ∈ Md, star A ∈ Md := by
    intro A hA
    refine (hMd _).mpr (fun i c j hj => ?_)
    rw [hadj]
    exact hin2 i c _ ((hMd A).mp hA j 1 i hj.symm)
  have hstar_eig : ∀ (A : lp (fun _ : X => ℂ) 2 →L[ℂ] lp (fun _ : X => ℂ) 2) i,
      (star A (e i 1)) i = (starRingEnd ℂ) ((A (e i 1)) i) := by
    intro A i
    rw [hadj, hin3]
  have hproj : ∀ i : X, ∃ P : lp (fun _ : X => ℂ) 2 →L[ℂ] lp (fun _ : X => ℂ) 2,
      (∀ (x : lp (fun _ : X => ℂ) 2) k, (P x) k = (if k = i then 1 else 0) * x k) ∧ P ∈ Md := by
    intro i
    obtain ⟨P, hP, -⟩ := hD (fun k => if k = i then 1 else 0) 1 zero_le_one (fun k => by
      by_cases hk : k = i
      · rw [if_pos hk, norm_one]
      · rw [if_neg hk, norm_zero]
        exact zero_le_one)
    exact ⟨P, hP, (hMd P).mpr (fun i' c' j' hj' => by rw [hP, he_ne i' c' j' hj', mul_zero])⟩
  have hcent : Set.centralizer Md = Md := by
    refine Set.ext fun T => ⟨fun hT => ?_, fun hT => ?_⟩
    · refine (hMd T).mpr (fun i c j hj => ?_)
      obtain ⟨P, hP, hPM⟩ := hproj i
      have hcomm : P * T = T * P := hT P hPM
      have hPe : P (e i c) = e i c := lp.ext (funext fun k => by
        rw [hP]
        by_cases hk : k = i
        · rw [if_pos hk, one_mul]
        · rw [if_neg hk, zero_mul, he_ne i c k hk])
      have h1 : (P * T) (e i c) = (T * P) (e i c) := by rw [hcomm]
      have h2 : P (T (e i c)) = T (P (e i c)) := h1
      have h3 : (T (e i c)) j = (P (T (e i c))) j := by rw [h2, hPe]
      rw [h3, hP, if_neg hj, zero_mul]
    · exact fun m hm => ContinuousLinearMap.ext fun x => lp.ext (funext fun k => by
        show (m (T x)) k = (T (m x)) k
        rw [hdiag m hm (T x) k, hdiag T hT x k, hdiag T hT (m x) k, hdiag m hm x k]
        ring)
  have hMdadd : ∀ A B, A ∈ Md → B ∈ Md → A + B ∈ Md := by
    intro A B hA hB
    refine (hMd _).mpr (fun i c j hj => ?_)
    show (A (e i c)) j + (B (e i c)) j = 0
    rw [(hMd A).mp hA i c j hj, (hMd B).mp hB i c j hj, add_zero]
  have hMdmul : ∀ A B, A ∈ Md → B ∈ Md → A * B ∈ Md := by
    intro A B hA hB
    refine (hMd _).mpr (fun i c j hj => ?_)
    show (A (B (e i c))) j = 0
    rw [hdiag A hA (B (e i c)) j, (hMd B).mp hB i c j hj, mul_zero]
  have hMdsmul : ∀ (r : ℂ) A, A ∈ Md → r • A ∈ Md := by
    intro r A hA
    refine (hMd _).mpr (fun i c j hj => ?_)
    show r * (A (e i c)) j = 0
    rw [(hMd A).mp hA i c j hj, mul_zero]
  have hMdone : (1 : lp (fun _ : X => ℂ) 2 →L[ℂ] lp (fun _ : X => ℂ) 2) ∈ Md :=
    (hMd _).mpr (fun i c j hj => he_ne i c j hj)
  have hMdzero : (0 : lp (fun _ : X => ℂ) 2 →L[ℂ] lp (fun _ : X => ℂ) 2) ∈ Md :=
    (hMd _).mpr (fun _ _ _ _ => rfl)
  obtain ⟨M, hM⟩ : ∃ M : VonNeumannAlgebra (lp (fun _ : X => ℂ) 2), ∀ A, A ∈ M ↔ A ∈ Md :=
    ⟨{ carrier := Md
       mul_mem' := fun {A B} hA hB => hMdmul A B hA hB
       one_mem' := hMdone
       add_mem' := fun {A B} hA hB => hMdadd A B hA hB
       zero_mem' := hMdzero
       algebraMap_mem' := fun r => by
         rw [Algebra.algebraMap_eq_smul_one]
         exact hMdsmul r 1 hMdone
       star_mem' := fun {A} hA => hstar A hA
       centralizer_centralizer' := by rw [hcent, hcent] }, fun _ => Iff.rfl⟩
  -- M has no separating vector
  have hnosep : ¬ ∃ y : lp (fun _ : X => ℂ) 2,
      OMA.S_mo_328517.Separates (M : Set (lp (fun _ : X => ℂ) 2 →L[ℂ] lp (fun _ : X => ℂ) 2)) y := by
    rintro ⟨y, hy⟩
    obtain ⟨i, hi⟩ : ∃ i, y i = 0 := by
      by_contra hne
      rw [not_exists] at hne
      have hsm : Summable (fun i => ‖y i‖ ^ (2 : ENNReal).toReal) :=
        (lp.memℓp y).summable (by norm_num)
      have hcount := hsm.countable_support
      have huniv : Function.support (fun i => ‖y i‖ ^ (2 : ENNReal).toReal) = Set.univ :=
        Set.eq_univ_of_forall fun i => by
          rw [Function.mem_support]
          exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr (hne i)) _).ne'
      rw [huniv, Set.countable_univ_iff] at hcount
      have hne' : Nonempty X := ⟨(hφ.2 (fun _ => false)).choose⟩
      obtain ⟨f, hf⟩ := exists_surjective_nat X
      obtain ⟨w, hw⟩ := hφ.2 (fun n => !(φ (f n) n))
      obtain ⟨n, hn⟩ := hf w
      have h1 := congrFun hw n
      rw [← hn] at h1
      exact absurd h1 (by simp)
    obtain ⟨P, hP, hPM⟩ := hproj i
    have hPy : P y = 0 := lp.ext (funext fun k => by
      show (P y) k = 0
      rw [hP]
      by_cases hk : k = i
      · rw [hk, hi, mul_zero]
      · rw [if_neg hk, zero_mul])
    have hP0 : P = 0 := hy P ((hM P).mpr hPM) hPy
    have h1 : (P (e i 1)) i = 0 :=
      congrArg (fun T : lp (fun _ : X => ℂ) 2 →L[ℂ] lp (fun _ : X => ℂ) 2 => (T (e i 1)) i) hP0
    rw [hP, if_pos rfl, he_self, mul_one] at h1
    exact one_ne_zero h1
  -- the dense subalgebra
  obtain ⟨Uc, hUc⟩ : ∃ Uc : Set (lp (fun _ : X => ℂ) 2 →L[ℂ] lp (fun _ : X => ℂ) 2),
      ∀ A, A ∈ Uc ↔ (A ∈ Md ∧ ∃ N : ℕ, ∀ ω ω' : X, (∀ i < N, φ ω i = φ ω' i) →
        (A (e ω 1)) ω = (A (e ω' 1)) ω') :=
    ⟨{A | A ∈ Md ∧ ∃ N : ℕ, ∀ ω ω' : X, (∀ i < N, φ ω i = φ ω' i) →
        (A (e ω 1)) ω = (A (e ω' 1)) ω'}, fun _ => Iff.rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : NonUnitalStarSubalgebra ℂ
      (lp (fun _ : X => ℂ) 2 →L[ℂ] lp (fun _ : X => ℂ) 2), ∀ A, A ∈ U ↔ A ∈ Uc := by
    refine ⟨{ carrier := Uc, add_mem' := ?_, zero_mem' := ?_, mul_mem' := ?_, smul_mem' := ?_,
              star_mem' := ?_ }, fun _ => Iff.rfl⟩
    · intro A B hA hB
      obtain ⟨hA1, N1, hA2⟩ := (hUc A).mp hA
      obtain ⟨hB1, N2, hB2⟩ := (hUc B).mp hB
      refine (hUc _).mpr ⟨hMdadd A B hA1 hB1, max N1 N2, fun ω ω' h => ?_⟩
      show (A (e ω 1)) ω + (B (e ω 1)) ω = (A (e ω' 1)) ω' + (B (e ω' 1)) ω'
      rw [hA2 ω ω' (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))),
        hB2 ω ω' (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _)))]
    · exact (hUc 0).mpr ⟨hMdzero, 0, fun _ _ _ => rfl⟩
    · intro A B hA hB
      obtain ⟨hA1, N1, hA2⟩ := (hUc A).mp hA
      obtain ⟨hB1, N2, hB2⟩ := (hUc B).mp hB
      refine (hUc _).mpr ⟨hMdmul A B hA1 hB1, max N1 N2, fun ω ω' h => ?_⟩
      show (A (B (e ω 1))) ω = (A (B (e ω' 1))) ω'
      rw [hdiag A hA1 (B (e ω 1)) ω, hdiag A hA1 (B (e ω' 1)) ω',
        hA2 ω ω' (fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _))),
        hB2 ω ω' (fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _)))]
    · intro r A hA
      obtain ⟨hA1, N1, hA2⟩ := (hUc A).mp hA
      refine (hUc _).mpr ⟨hMdsmul r A hA1, N1, fun ω ω' h => ?_⟩
      show r * (A (e ω 1)) ω = r * (A (e ω' 1)) ω'
      rw [hA2 ω ω' h]
    · intro A hA
      obtain ⟨hA1, N1, hA2⟩ := (hUc A).mp hA
      refine (hUc _).mpr ⟨hstar A hA1, N1, fun ω ω' h => ?_⟩
      rw [hstar_eig, hstar_eig, hA2 ω ω' h]
  have hUM : (U : Set (lp (fun _ : X => ℂ) 2 →L[ℂ] lp (fun _ : X => ℂ) 2)) ⊆ M :=
    fun A hA => (hM A).mpr ((hUc A).mp ((hU A).mp hA)).1
  -- a countable dense family of points
  obtain ⟨s, hsinj, hsd⟩ : ∃ s : ℕ → X, Function.Injective s ∧
      ∀ (ω : X) (N : ℕ), ∃ n, ∀ i < N, φ (s n) i = φ ω i := by
    choose ψ hψ using hφ.2
    refine ⟨fun n => ψ (fun i => decide (i ∈ Denumerable.ofNat (Finset ℕ) n)), ?_, ?_⟩
    · intro n m h
      have h' : ψ (fun i => decide (i ∈ Denumerable.ofNat (Finset ℕ) n)) =
          ψ (fun i => decide (i ∈ Denumerable.ofNat (Finset ℕ) m)) := h
      have h1 := congrArg φ h'
      rw [hψ, hψ] at h1
      have h2 : Denumerable.ofNat (Finset ℕ) n = Denumerable.ofNat (Finset ℕ) m :=
        Finset.ext fun i => decide_eq_decide.mp (congrFun h1 i)
      rw [← Denumerable.encode_ofNat (α := Finset ℕ) n,
        ← Denumerable.encode_ofNat (α := Finset ℕ) m, h2]
    · intro ω N
      refine ⟨@Encodable.encode (Finset ℕ) Denumerable.toEncodable
          ((Finset.range N).filter (fun i => φ ω i = true)),
        fun i hi => ?_⟩
      show φ (ψ _) i = φ ω i
      rw [hψ, Denumerable.ofNat_encode]
      by_cases hb : φ ω i = true
      · rw [hb]
        exact decide_eq_true (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hb⟩)
      · rw [Bool.not_eq_true] at hb
        rw [hb]
        exact decide_eq_false (fun hmem => by
          rw [Finset.mem_filter, hb] at hmem
          exact Bool.noConfusion hmem.2)
  -- a separating vector for U
  have hnorm : ∀ n : ℕ, ‖((1 / 2 : ℂ)) ^ n • e (s n) 1‖ = (1 / 2 : ℝ) ^ n := fun n => by
    rw [norm_smul, he_norm, norm_one, mul_one, norm_pow]
    norm_num
  have hsumm : Summable (fun n : ℕ => ((1 / 2 : ℂ)) ^ n • e (s n) 1) :=
    Summable.of_norm (summable_geometric_two.congr (fun n => (hnorm n).symm))
  obtain ⟨x, hx⟩ : ∃ x : lp (fun _ : X => ℂ) 2,
      HasSum (fun n : ℕ => ((1 / 2 : ℂ)) ^ n • e (s n) 1) x := ⟨_, hsumm.hasSum⟩
  have hxs : ∀ m, x (s m) = (1 / 2 : ℂ) ^ m := by
    intro m
    have h2 := hx.mapL (lp.evalCLM ℂ (fun _ : X => ℂ) 2 (s m))
    have h2' : HasSum (fun n : ℕ => (((1 / 2 : ℂ)) ^ n • e (s n) 1) (s m)) (x (s m)) := h2
    have h3 : HasSum (fun n : ℕ => (((1 / 2 : ℂ)) ^ n • e (s n) 1) (s m))
        ((((1 / 2 : ℂ)) ^ m • e (s m) 1) (s m)) :=
      hasSum_single m (fun n hn => by
        show (1 / 2 : ℂ) ^ n * (e (s n) 1) (s m) = 0
        rw [he_ne (s n) 1 (s m) (fun h => hn (hsinj h).symm), mul_zero])
    have h4 : x (s m) = (((1 / 2 : ℂ)) ^ m • e (s m) 1) (s m) := h2'.unique h3
    rw [h4]
    show (1 / 2 : ℂ) ^ m * (e (s m) 1) (s m) = _
    rw [he_self, mul_one]
  have hsepU : OMA.S_mo_328517.Separates
      (U : Set (lp (fun _ : X => ℂ) 2 →L[ℂ] lp (fun _ : X => ℂ) 2)) x := by
    intro A hAU hAx
    obtain ⟨hA1, N, hA2⟩ := (hUc A).mp ((hU A).mp hAU)
    have ha : ∀ ω, (A (e ω 1)) ω = 0 := by
      intro ω
      obtain ⟨n, hn⟩ := hsd ω N
      rw [← hA2 (s n) ω hn]
      have h1 : (A x) (s n) = 0 := congrArg (fun v : lp (fun _ : X => ℂ) 2 => v (s n)) hAx
      rw [hdiag A hA1, hxs] at h1
      exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero _ (by norm_num))
    exact ContinuousLinearMap.ext fun y => lp.ext (funext fun k => by
      show (A y) k = 0
      rw [hdiag A hA1, ha, zero_mul])
  -- density
  have hdense : ∀ A ∈ M, (fun x : lp (fun _ : X => ℂ) 2 => A x) ∈ closure
      ((fun T : lp (fun _ : X => ℂ) 2 →L[ℂ] lp (fun _ : X => ℂ) 2 => fun x => T x) ''
        (U : Set (lp (fun _ : X => ℂ) 2 →L[ℂ] lp (fun _ : X => ℂ) 2))) := by
    intro A hA
    have hAd := (hM A).mp hA
    have haA : ∀ i, ‖(A (e i 1)) i‖ ≤ ‖A‖ := fun i =>
      (lp.norm_apply_le_norm two_ne_zero _ i).trans ((A.le_opNorm _).trans (by
        rw [he_norm, norm_one, mul_one]))
    rw [mem_closure_iff]
    intro o ho hfo
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp ho _ hfo
    have hε : ∀ y : lp (fun _ : X => ℂ) 2, ∃ ε : ℝ, 0 < ε ∧
        (y ∈ I → Metric.ball (A y) ε ⊆ u y) := by
      intro y
      by_cases hy : y ∈ I
      · obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp (hu y hy).1 (A y) (hu y hy).2
        exact ⟨ε, hε, fun _ => hb⟩
      · exact ⟨1, one_pos, fun h => absurd h hy⟩
    choose ε hε0 hεb using hε
    have hev : ∀ y ∈ I, ∀ᶠ F : Finset X in Filter.atTop,
        ‖y - ∑ i ∈ F, e i (y i)‖ * (2 * ‖A‖ + 1) < ε y := by
      intro y _
      have hc : 0 < 2 * ‖A‖ + 1 := by positivity
      have h := hsum y
      rw [HasSum, Metric.tendsto_nhds] at h
      have h' : ∀ᶠ F : Finset X in Filter.atTop,
          dist (∑ i ∈ F, e i (y i)) y < ε y / (2 * ‖A‖ + 1) := h _ (div_pos (hε0 y) hc)
      exact h'.mono fun F hF => by
        rw [dist_comm, dist_eq_norm] at hF
        exact (lt_div_iff₀ hc).mp hF
    obtain ⟨F, hF⟩ := ((Filter.eventually_all_finset I).mpr hev).exists
    have hd : ∀ ω ω' : X, ∃ i, ω ≠ ω' → φ ω i ≠ φ ω' i := by
      intro ω ω'
      by_cases h : ∃ i, φ ω i ≠ φ ω' i
      · obtain ⟨i, hi⟩ := h
        exact ⟨i, fun _ => hi⟩
      · exact ⟨0, fun hne =>
          absurd (hφ.1 (funext fun i => by_contra fun hi => h ⟨i, hi⟩)) hne⟩
    choose d hd using hd
    obtain ⟨N, hNdef⟩ : ∃ N : ℕ, N = (F ×ˢ F).sup (fun p => d p.1 p.2) + 1 := ⟨_, rfl⟩
    have hN : ∀ ω ∈ F, ∀ ω' ∈ F, (∀ i < N, φ ω i = φ ω' i) → ω = ω' := by
      intro ω hω ω' hω' hag
      by_contra hne
      refine hd ω ω' hne (hag _ ?_)
      rw [hNdef]
      have hmem : (ω, ω') ∈ F ×ˢ F := Finset.mem_product.mpr ⟨hω, hω'⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun p : X × X => d p.1 p.2) hmem)
    obtain ⟨b, hb⟩ : ∃ b : X → ℂ, ∀ ω, b ω =
        ∑ ω₀ ∈ F, if (∀ i < N, φ ω₀ i = φ ω i) then (A (e ω₀ 1)) ω₀ else 0 :=
      ⟨_, fun _ => rfl⟩
    have hbF : ∀ ω ∈ F, b ω = (A (e ω 1)) ω := by
      intro ω hω
      rw [hb, Finset.sum_eq_single ω]
      · rw [if_pos (fun i _ => rfl)]
      · intro ω₀ h0 hne
        rw [if_neg (fun h => hne (hN ω₀ h0 ω hω h))]
      · intro h
        exact absurd hω h
    have hbnorm : ∀ ω, ‖b ω‖ ≤ ‖A‖ := by
      intro ω
      rw [hb]
      by_cases hex : ∃ ω₀ ∈ F, ∀ i < N, φ ω₀ i = φ ω i
      · obtain ⟨ω₀, h0, hag⟩ := hex
        rw [Finset.sum_eq_single ω₀]
        · rw [if_pos hag]
          exact haA ω₀
        · intro ω₁ h1 hne
          rw [if_neg (fun h => hne (hN ω₁ h1 ω₀ h0
            (fun i hi => (h i hi).trans (hag i hi).symm)))]
        · intro h
          exact absurd h0 h
      · have hz : (∑ ω₀ ∈ F, if (∀ i < N, φ ω₀ i = φ ω i) then (A (e ω₀ 1)) ω₀ else 0) = 0 :=
          Finset.sum_eq_zero (fun ω₀ h0 => if_neg (fun h => hex ⟨ω₀, h0, h⟩))
        rw [hz, norm_zero]
        exact norm_nonneg _
    have hbloc : ∀ ω ω', (∀ i < N, φ ω i = φ ω' i) → b ω = b ω' := by
      intro ω ω' h
      rw [hb, hb]
      exact Finset.sum_congr rfl (fun ω₀ _ => by
        have hiff : (∀ i < N, φ ω₀ i = φ ω i) ↔ (∀ i < N, φ ω₀ i = φ ω' i) :=
          ⟨fun h1 i hi => (h1 i hi).trans (h i hi),
            fun h1 i hi => (h1 i hi).trans (h i hi).symm⟩
        exact if_congr hiff rfl rfl)
    obtain ⟨B, hB, hBn⟩ := hD b ‖A‖ (norm_nonneg _) hbnorm
    have hBd : B ∈ Md :=
      (hMd B).mpr (fun i c j hj => by rw [hB, he_ne i c j hj, mul_zero])
    have hBU : B ∈ U := (hU B).mpr ((hUc B).mpr ⟨hBd, N, fun ω ω' h => by
      rw [hB, hB, he_self, he_self, hbloc ω ω' h]⟩)
    refine ⟨fun x => B x, hsub (fun y hy => hεb y hy ?_), ⟨B, hBU, rfl⟩⟩
    show dist (B y) (A y) < ε y
    rw [dist_eq_norm]
    have hyF : B (∑ i ∈ F, e i (y i)) = A (∑ i ∈ F, e i (y i)) := by
      rw [map_sum, map_sum]
      exact Finset.sum_congr rfl (fun i hi => lp.ext (funext fun k => by
        rw [hB, hdiag A hAd]
        by_cases hk : k = i
        · rw [hk, hbF i hi]
        · rw [he_ne i _ k hk, mul_zero, mul_zero]))
    have hz : B y - A y = B (y - ∑ i ∈ F, e i (y i)) - A (y - ∑ i ∈ F, e i (y i)) := by
      rw [map_sub, map_sub, hyF]
      abel
    have h1 : ‖B (y - ∑ i ∈ F, e i (y i))‖ ≤ ‖A‖ * ‖y - ∑ i ∈ F, e i (y i)‖ :=
      (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right hBn (norm_nonneg _))
    have h2 : ‖A (y - ∑ i ∈ F, e i (y i))‖ ≤ ‖A‖ * ‖y - ∑ i ∈ F, e i (y i)‖ := A.le_opNorm _
    have h3 := norm_sub_le (B (y - ∑ i ∈ F, e i (y i))) (A (y - ∑ i ∈ F, e i (y i)))
    rw [hz]
    linarith [hF y hy, norm_nonneg (y - ∑ i ∈ F, e i (y i))]
  obtain ⟨y, hy⟩ := hmain' M U hUM hdense ⟨x, hsepU⟩
  exact hnosep ⟨y, hy⟩
