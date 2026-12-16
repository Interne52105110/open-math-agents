import OMAStatements.S_mo_53174
import Mathlib

/-!
Use matrix units to recover a row of a commuting operator and to split a
faithful semisimple module into rectangular blocks. For the regular actions
use the coefficient equivalence with the group algebra and split that algebra.
-/

open OMA.S_mo_53174 in
theorem OMA.solution : type_of% @OMA.S_mo_53174.main := by
  classical
  have cent {F V : Type} [Field F] [AddCommGroup V] [Module F V]
      (A : Subalgebra F (Module.End F V)) (r : ℕ) (d m : Fin r → ℕ)
      (hd : ∀ i, 0 < d i)
      (e : V ≃ₗ[F] (Π i, Matrix (Fin (d i)) (Fin (m i)) F))
      (ha : ∀ T : Module.End F V, T ∈ A ↔
        ∃ X : Π i, Matrix (Fin (d i)) (Fin (d i)) F, ∀ v i, e (T v) i = X i * e v i)
      (T : Module.End F V) : T ∈ centralizerSubalg A ↔
        ∃ Y : Π i, Matrix (Fin (m i)) (Fin (m i)) F, ∀ v i, e (T v) i = e v i * Y i := by
    rw [centralizerSubalg, Subalgebra.mem_centralizer_iff]
    constructor
    · intro h
      let W := Π i, Matrix (Fin (d i)) (Fin (m i)) F
      let z (i) : Fin (d i) := ⟨0, hd i⟩
      let b (i) (k : Fin (m i)) : W := Pi.single i (Matrix.single (z i) k 1)
      refine ⟨fun i => Matrix.of fun k l => e (T (e.symm (b i k))) i (z i) l, ?_⟩
      intro v i
      ext j l
      let X : Π a, Matrix (Fin (d a)) (Fin (d a)) F :=
        Pi.single i (Matrix.single (z i) j 1)
      let S : Module.End F V :=
        { toFun := fun w => e.symm (fun a => X a * e w a)
          map_add' := by
            intro u w
            rw [← map_add]
            congr 1
            funext a
            simp [Matrix.mul_add]
          map_smul' := by
            intro t w
            simp only [RingHom.id_apply, ← map_smul]
            congr 1
            funext a
            simp [Matrix.mul_smul] }
      have hs (w) (a) : e (S w) a = X a * e w a :=
        congrFun (e.apply_symm_apply _) a
      have eq : S v = ∑ k, e v i j k • e.symm (b i k) := by
        apply e.injective
        rw [map_sum]
        simp_rw [map_smul, LinearEquiv.apply_symm_apply]
        funext a
        rw [hs, Finset.sum_apply]
        by_cases hai : a = i
        · subst a
          ext u w
          rw [Matrix.sum_apply]
          by_cases hu : u = z i
          · subst u
            simp [X, b, Matrix.single_apply]
          · simp [X, b, Matrix.single_mul_apply_of_ne _ _ _ _ _ hu, Ne.symm hu]
        · simp [X, b, Pi.single_eq_of_ne hai]
      have hc : S (T v) = T (S v) :=
        DFunLike.congr_fun (h S ((ha S).mpr ⟨X, hs⟩)) v
      have he := congrArg (fun w => e w i (z i) l) hc
      change e (S (T v)) i (z i) l = e (T (S v)) i (z i) l at he
      rw [hs, eq, map_sum, map_sum, Finset.sum_apply, Matrix.sum_apply] at he
      simp [X] at he
      simpa only [Matrix.mul_apply, Matrix.of_apply] using he
    · rintro ⟨Y, hy⟩ S hs
      obtain ⟨X, hx⟩ := (ha S).mp hs
      apply LinearMap.ext
      intro v
      apply e.injective
      funext i
      change e (S (T v)) i = e (T (S v)) i
      rw [hx, hy, hy, hx, Matrix.mul_assoc]
  have dualPair {F V : Type} [Field F] [AddCommGroup V] [Module F V]
      (A B : Subalgebra F (Module.End F V)) (h : IsMultiplicityFreePair A B) :
      centralizerSubalg A = B ∧ centralizerSubalg B = A := by
    obtain ⟨r, d, m, hd, hm, e, ha, hb⟩ := h
    constructor
    · exact SetLike.ext fun T => (cent A r d m hd e ha T).trans (hb T).symm
    · let t : V ≃ₗ[F] (Π i, Matrix (Fin (m i)) (Fin (d i)) F) :=
        { toFun := fun v i => (e v i).transpose
          invFun := fun w => e.symm (fun i => (w i).transpose)
          left_inv := fun v => e.symm_apply_apply v
          right_inv := by intro w; simp
          map_add' := by intro x y; funext i; simp
          map_smul' := by intro a y; funext i; simp }
      have ht (T : Module.End F V) : T ∈ B ↔
          ∃ Y : Π i, Matrix (Fin (m i)) (Fin (m i)) F, ∀ v i, t (T v) i = Y i * t v i := by
        rw [hb]
        constructor
        · rintro ⟨Y, hY⟩
          refine ⟨fun i => (Y i).transpose, fun v i => ?_⟩
          change (e (T v) i).transpose = _ * (e v i).transpose
          rw [hY, Matrix.transpose_mul]
        · rintro ⟨Y, hY⟩
          exact ⟨fun i => (Y i).transpose, fun v i => by
            have hh := congrArg Matrix.transpose (hY v i)
            rw [Matrix.transpose_mul] at hh
            exact hh⟩
      apply SetLike.ext
      intro T
      rw [cent B r m d hm t ht, ha]
      constructor
      · rintro ⟨Y, hY⟩
        exact ⟨fun i => (Y i).transpose, fun v i => by
          have hh := congrArg Matrix.transpose (hY v i)
          rw [Matrix.transpose_mul] at hh
          exact hh⟩
      · rintro ⟨Y, hY⟩
        refine ⟨fun i => (Y i).transpose, fun v i => ?_⟩
        change (e (T v) i).transpose = (e v i).transpose * _
        rw [hY, Matrix.transpose_mul]
  refine ⟨?_, fun A B => dualPair A B, ?_, ?_⟩
  case refine_2 =>
    intro F V _ _ _ A B h
    obtain ⟨ha, hb⟩ := dualPair A B h
    constructor
    · exact (Subalgebra.centralizer_coe_sup A B).trans ((congrArg₂ (· ⊓ ·) ha hb).trans (inf_comm _ _))
    · intro S T hs ht
      have hh : T ∈ centralizerSubalg A := by rw [ha]; exact ht.2
      exact (Subalgebra.mem_centralizer_iff F).mp hh S hs.1
  case refine_1 =>
    intro F V _ _ _ _ _ A h
    let B := Module.finBasis F V
    let l : A →ₗ[A] (Fin (Module.finrank F V) → V) :=
      { toFun := fun a i => a.val (B i)
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have ss : IsSemisimpleRing A := IsSemisimpleModule.of_injective l (by
      intro a b hab
      exact Subtype.ext (B.ext fun i => congrFun hab i))
    obtain ⟨r, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed F A
    let ρ : (Π i, Matrix (Fin (d i)) (Fin (d i)) F) →ₐ[F] Module.End F V := A.val.comp e.symm.toAlgHom
    have inj : Function.Injective ρ := fun _ _ he => e.symm.injective (Subtype.ext he)
    have pos (i) : 0 < d i := Nat.pos_of_ne_zero (hd i).out
    let z (i) : Fin (d i) := ⟨0, pos i⟩
    let E (i) (a b : Fin (d i)) : (Π i, Matrix (Fin (d i)) (Fin (d i)) F) := Pi.single i (Matrix.single a b 1)
    have em (i) (a b c : Fin (d i)) : E i a b * E i b c = E i a c := by
      funext j
      change E i a b j * E i b c j = E i a c j
      by_cases hj : j = i
      · subst j; simp [E]
      · simp [E, Pi.single_eq_of_ne hj]
    let P (i) := ρ (E i (z i) (z i))
    let R (i) := LinearMap.range (P i)
    let m (i) := Module.finrank F (R i)
    have pm (i) : 0 < m i := by
      have ne : P i ≠ 0 := by
        intro he
        have h0 := inj (show ρ (E i (z i) (z i)) = ρ 0 from he.trans (map_zero ρ).symm)
        have h1 := congrArg (fun M : (Π i, Matrix (Fin (d i)) (Fin (d i)) F) => M i (z i) (z i)) h0
        simp [E] at h1
      apply Module.finrank_pos_iff_exists_ne_zero.mpr
      by_contra! hz
      exact ne (LinearMap.ext fun v => congrArg Subtype.val
        (hz (⟨P i v, v, rfl⟩ : R i)))
    let b (i) : R i ≃ₗ[F] (Fin (m i) → F) := (Module.finBasis F (R i)).equivFun
    let row (i) (j : Fin (d i)) : V →ₗ[F] R i :=
      (ρ (E i (z i) j)).codRestrict (R i) fun v => by
        refine ⟨ρ (E i (z i) j) v, ?_⟩
        change (ρ (E i (z i) (z i)) * ρ (E i (z i) j)) v = _
        rw [← map_mul, em]
    let Φ : V →ₗ[F] Π i, Matrix (Fin (d i)) (Fin (m i)) F :=
      { toFun := fun v i => Matrix.of fun j => b i (row i j v)
        map_add' := by intro x y; funext i; ext j k; simp
        map_smul' := by intro a x; funext i; ext j k; simp }
    have act (X : (Π i, Matrix (Fin (d i)) (Fin (d i)) F)) (v) (i) : Φ (ρ X v) i = X i * Φ v i := by
      ext j k
      have hrow : E i (z i) j * X = ∑ t, X i j t • E i (z i) t := by
        funext a
        change E i (z i) j a * X a = _
        rw [Finset.sum_apply]
        by_cases hai : a = i
        · subst a
          ext u w
          rw [Matrix.sum_apply]
          by_cases hu : u = z i
          · subst u
            simp [E, Matrix.single_apply]
          · simp [E, Matrix.single_mul_apply_of_ne _ _ _ _ _ hu, Ne.symm hu]
        · simp [E, Pi.single_eq_of_ne hai]
      have hr : row i j (ρ X v) = ∑ t, X i j t • row i t v := by
        apply Subtype.ext
        change (ρ (E i (z i) j) * ρ X) v = _
        rw [← map_mul, hrow, map_sum, LinearMap.sum_apply]
        rw [Submodule.coe_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [map_smul]
        rfl
      change b i (row i j (ρ X v)) k = _
      rw [hr, map_sum, Finset.sum_apply, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun t _ => congrFun (map_smul (b i) (X i j t) (row i t v)) k
    have one : ∑ i, ∑ j, E i j j = 1 := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · rw [Finset.sum_apply]
        simp only [E, Pi.single_eq_same]
        exact Matrix.sum_single_one
      · intro a _ ha
        simp [Finset.sum_apply, E, Pi.single_eq_of_ne (Ne.symm ha)]
      · simp
    have fi : Function.Injective Φ := by
      intro v w hΦ
      have hh (i) (j : Fin (d i)) : ρ (E i j j) v = ρ (E i j j) w := by
        have eq := (b i).injective (show b i (row i j v) = b i (row i j w) from
          congrArg (fun M => M i j) hΦ)
        have he : ρ (E i (z i) j) v = ρ (E i (z i) j) w := congrArg Subtype.val eq
        rw [← em i j (z i) j, map_mul, Module.End.mul_apply, Module.End.mul_apply, he]
      suffices (ρ 1) v = (ρ 1) w by simpa using this
      rw [← one]
      simp only [map_sum, LinearMap.sum_apply, hh]
    have fs : Function.Surjective Φ := by
      intro M
      have ex (i) (j : Fin (d i)) : ∃ v, Φ v i (z i) = M i j := by
        obtain ⟨v, hv⟩ := ((b i).symm (M i j)).property
        have hrow : row i (z i) v = (b i).symm (M i j) := Subtype.ext hv
        exact ⟨v, (congrArg (b i) hrow).trans ((b i).apply_symm_apply _)⟩
      choose v hv using ex
      refine ⟨∑ i, ∑ j, ρ (E i j (z i)) (v i j), ?_⟩
      simp only [map_sum]
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · rw [Finset.sum_apply]
        ext j k
        rw [Matrix.sum_apply, Finset.sum_eq_single j]
        · rw [act]
          simpa [E] using congrFun (hv i j) k
        · intro a _ ha
          rw [act]
          simp [E, Matrix.single_mul_apply_of_ne _ _ _ _ _ (Ne.symm ha)]
        · simp
      · intro a _ ha
        simp [Finset.sum_apply, act, E, Pi.single_eq_of_ne (Ne.symm ha)]
      · simp
    let ψ := LinearEquiv.ofBijective Φ ⟨fi, fs⟩
    have ha (T : Module.End F V) : T ∈ A ↔ ∃ X : (Π i, Matrix (Fin (d i)) (Fin (d i)) F), ∀ v i, ψ (T v) i = X i * ψ v i := by
      constructor
      · intro ht
        obtain ⟨X, hX⟩ := e.symm.surjective ⟨T, ht⟩
        have he : ρ X = T := congrArg Subtype.val hX
        exact ⟨X, fun v i => by rw [← he]; exact act X v i⟩
      · rintro ⟨X, hx⟩
        have he : T = ρ X := LinearMap.ext fun v => fi (funext fun i =>
          (hx v i).trans (act X v i).symm)
        rw [he]
        exact (e.symm X).property
    have pair : IsMultiplicityFreePair A (centralizerSubalg A) :=
      ⟨r, d, m, pos, pm, ψ, ha, cent A r d m pos ψ ha⟩
    exact ⟨pair, (dualPair _ _ pair).2⟩
  case refine_3 =>
    intro F G _ _ _ _ _
    have nz : NeZero (Nat.card G : F) :=
      ⟨by rw [Nat.card_eq_fintype_card]; exact Invertible.ne_zero _⟩
    let u : (MonoidAlgebra F G) ≃ₗ[F] (G → F) :=
      (MonoidAlgebra.coeffLinearEquiv F).trans (Finsupp.linearEquivFunOnFinite F F G)
    obtain ⟨r, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed F (MonoidAlgebra F G)
    let Φ := u.symm.trans e.toLinearEquiv
    have pos (i) : 0 < d i := Nat.pos_of_ne_zero (hd i).out
    have genL (g : G) (v : G → F) : u.symm (leftTrans g v) =
        (MonoidAlgebra.of F G g) * u.symm v := by
      apply u.injective
      rw [u.apply_symm_apply]
      funext x
      change v (g⁻¹ * x) = (MonoidAlgebra.single g 1 * u.symm v).coeff x
      rw [MonoidAlgebra.coeff_single_mul_apply, one_mul]
      exact (congrFun (u.apply_symm_apply v) _).symm
    have blocksL (T : Module.End F (G → F)) : T ∈ leftRegSubalg F G ↔
        ∃ X : Π i, Matrix (Fin (d i)) (Fin (d i)) F, ∀ v i, Φ (T v) i = X i * Φ v i := by
      have all' (a : (MonoidAlgebra F G)) : ∃ S : Module.End F (G → F), S ∈ leftRegSubalg F G ∧
          ∀ v, u.symm (S v) = a * u.symm v := by
        induction a using MonoidAlgebra.induction_on with
        | of g =>
          refine ⟨leftTrans g, Algebra.subset_adjoin ⟨_, rfl⟩, ?_⟩
          exact genL g
        | add x y hx hy =>
          obtain ⟨S, hs, hS⟩ := hx
          obtain ⟨R, hr, hR⟩ := hy
          exact ⟨S + R, add_mem hs hr, fun v => by
            rw [LinearMap.add_apply, map_add, hS, hR, add_mul]⟩
        | smul a x hx =>
          obtain ⟨S, hs, hS⟩ := hx
          exact ⟨a • S, (leftRegSubalg F G).smul_mem hs a, fun v => by
            rw [LinearMap.smul_apply, map_smul, hS, smul_mul_assoc]⟩
      have rep (ht : T ∈ leftRegSubalg F G) : ∃ x : (MonoidAlgebra F G), ∀ v, u.symm (T v) = x * u.symm v := by
        unfold leftRegSubalg at ht
        induction ht using Algebra.adjoin_induction with
        | mem S hs =>
          obtain ⟨g, rfl⟩ := hs
          exact ⟨_, genL g⟩
        | algebraMap a =>
          refine ⟨algebraMap F (MonoidAlgebra F G) a, fun v => ?_⟩
          change u.symm (a • v) = _
          rw [map_smul, Algebra.smul_def]
        | add x y _ _ hx hy =>
          obtain ⟨a, ha⟩ := hx
          obtain ⟨b, hb⟩ := hy
          exact ⟨a + b, fun v => by rw [LinearMap.add_apply, map_add, ha, hb, add_mul]⟩
        | mul x y _ _ hx hy =>
          obtain ⟨a, ha⟩ := hx
          obtain ⟨b, hb⟩ := hy
          exact ⟨a * b, fun v => by rw [Module.End.mul_apply, ha, hb, mul_assoc]⟩
      constructor
      · intro ht
        obtain ⟨a, ha⟩ := rep ht
        refine ⟨e a, fun v i => ?_⟩
        change e (u.symm (T v)) i = _
        rw [ha, map_mul]
        rfl
      · rintro ⟨X, hx⟩
        obtain ⟨S, hs, hS⟩ := all' (e.symm X)
        have eq : T = S := by
          apply LinearMap.ext
          intro v
          apply Φ.injective
          funext i
          rw [hx]
          change _ = e (u.symm (S v)) i
          rw [hS, map_mul, e.apply_symm_apply]
          rfl
        exact eq.symm ▸ hs
    have genR (g : G) (v : G → F) : u.symm (rightTrans g v) =
        u.symm v * (MonoidAlgebra.of F G g⁻¹) := by
      apply u.injective
      rw [u.apply_symm_apply]
      funext x
      change v (x * g) = (u.symm v * MonoidAlgebra.single g⁻¹ 1).coeff x
      rw [MonoidAlgebra.coeff_mul_single_apply, inv_inv, mul_one]
      exact (congrFun (u.apply_symm_apply v) _).symm
    have blocksR (T : Module.End F (G → F)) : T ∈ rightRegSubalg F G ↔
        ∃ X : Π i, Matrix (Fin (d i)) (Fin (d i)) F, ∀ v i, Φ (T v) i = Φ v i * X i := by
      have all' (a : (MonoidAlgebra F G)) : ∃ S : Module.End F (G → F), S ∈ rightRegSubalg F G ∧
          ∀ v, u.symm (S v) = u.symm v * a := by
        induction a using MonoidAlgebra.induction_on with
        | of g =>
          refine ⟨rightTrans g⁻¹, Algebra.subset_adjoin ⟨_, rfl⟩, ?_⟩
          intro v
          simpa only [inv_inv] using genR g⁻¹ v
        | add x y hx hy =>
          obtain ⟨S, hs, hS⟩ := hx
          obtain ⟨R, hr, hR⟩ := hy
          exact ⟨S + R, add_mem hs hr, fun v => by
            rw [LinearMap.add_apply, map_add, hS, hR, mul_add]⟩
        | smul a x hx =>
          obtain ⟨S, hs, hS⟩ := hx
          exact ⟨a • S, (rightRegSubalg F G).smul_mem hs a, fun v => by
            rw [LinearMap.smul_apply, map_smul, hS, mul_smul_comm]⟩
      have rep (ht : T ∈ rightRegSubalg F G) : ∃ x : (MonoidAlgebra F G), ∀ v, u.symm (T v) = u.symm v * x := by
        unfold rightRegSubalg at ht
        induction ht using Algebra.adjoin_induction with
        | mem S hs =>
          obtain ⟨g, rfl⟩ := hs
          exact ⟨_, genR g⟩
        | algebraMap a =>
          refine ⟨algebraMap F (MonoidAlgebra F G) a, fun v => ?_⟩
          change u.symm (a • v) = _
          rw [map_smul, ← Algebra.commutes, ← Algebra.smul_def]
        | add x y _ _ hx hy =>
          obtain ⟨a, ha⟩ := hx
          obtain ⟨b, hb⟩ := hy
          exact ⟨a + b, fun v => by rw [LinearMap.add_apply, map_add, ha, hb, mul_add]⟩
        | mul x y _ _ hx hy =>
          obtain ⟨a, ha⟩ := hx
          obtain ⟨b, hb⟩ := hy
          exact ⟨b * a, fun v => by rw [Module.End.mul_apply, ha, hb, mul_assoc]⟩
      constructor
      · intro ht
        obtain ⟨a, ha⟩ := rep ht
        refine ⟨e a, fun v i => ?_⟩
        change e (u.symm (T v)) i = _
        rw [ha, map_mul]
        rfl
      · rintro ⟨X, hx⟩
        obtain ⟨S, hs, hS⟩ := all' (e.symm X)
        have eq : T = S := by
          apply LinearMap.ext
          intro v
          apply Φ.injective
          funext i
          rw [hx]
          change _ = e (u.symm (S v)) i
          rw [hS, map_mul, e.apply_symm_apply]
          rfl
        exact eq.symm ▸ hs
    have pair : IsMultiplicityFreePair (leftRegSubalg F G) (rightRegSubalg F G) :=
      ⟨r, d, d, pos, pos, Φ, blocksL, blocksR⟩
    obtain ⟨ha, hb⟩ := dualPair _ _ pair
    refine ⟨ha, hb, r, d, pos, ?_, Φ, blocksL, blocksR⟩
    have hh := Φ.finrank_eq
    rw [Module.finrank_pi, Module.finrank_pi_fintype] at hh
    simpa [Module.finrank_matrix, pow_two] using hh.symm
