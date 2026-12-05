import OMAStatements.S_mo_440201
import Mathlib

/-!
Part 1: the adjoin of `S` is the linear span of the monoid closure of `S`, whose elements are
list products, so it lies in `H = range J` iff all list products of `S` do; every subalgebra
is the adjoin of itself; the multipliers of `H` form a subalgebra, contained in `H` since `1 ∈ H`.
Part 2: on `Bool × Bool`, `H` is spanned by `1`, `e = [x.1]`, `h = [x.2]`. The algebra generated
by the idempotent `e` is spanned by `1, e` and lies in `H`, but `e * h ∉ H`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_440201.main := by
  refine ⟨fun {𝕜 X E} _ _ _ _ J hJ => ?_, ?_⟩
  · obtain ⟨-, -, x₀, k, hk, -⟩ := hJ
    have h1 : (1 : X → 𝕜) ∈ LinearMap.range J := ⟨k, hk⟩
    have gen : ∀ S : Set (X → 𝕜), OMA.S_mo_440201.ProductsIn (LinearMap.range J) S →
        ∀ f ∈ Algebra.adjoin 𝕜 S, f ∈ LinearMap.range J := by
      intro S hP f hf
      have hf' : f ∈ Submodule.span 𝕜 (↑(Submonoid.closure S) : Set (X → 𝕜)) := by
        rw [← Algebra.adjoin_eq_span]
        exact hf
      refine Submodule.span_le.mpr ?_ hf'
      intro g hg
      obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hg
      exact hP l hl
    have part1 : ∀ S, Algebra.adjoin 𝕜 S ∈ OMA.S_mo_440201.AlgebrasIn (LinearMap.range J) ↔
        OMA.S_mo_440201.ProductsIn (LinearMap.range J) S := by
      intro S
      constructor
      · intro hA l hl
        exact hA _ (Subalgebra.list_prod_mem _ fun f hf => Algebra.subset_adjoin (hl f hf))
      · exact gen S
    refine ⟨part1, ?_, ?_⟩
    · ext A
      constructor
      · intro hA
        exact ⟨(A : Set (X → 𝕜)), fun l hl => hA _ (Subalgebra.list_prod_mem A hl),
          (Algebra.adjoin_eq A).symm⟩
      · rintro ⟨S, hS, rfl⟩
        exact (part1 S).mpr hS
    · let M : Subalgebra 𝕜 (X → 𝕜) :=
        { carrier := {f | ∀ g ∈ LinearMap.range J, f * g ∈ LinearMap.range J}
          mul_mem' := fun {a b} ha hb g hg => by
            rw [mul_assoc]
            exact ha _ (hb g hg)
          add_mem' := fun {a b} ha hb g hg => by
            rw [add_mul]
            exact Submodule.add_mem _ (ha g hg) (hb g hg)
          algebraMap_mem' := fun c g hg => by
            rw [← Algebra.smul_def]
            exact Submodule.smul_mem _ c hg }
      refine ⟨M, fun f hf => ?_, fun f => Iff.rfl⟩
      have := hf 1 h1
      rwa [mul_one] at this
  · let J : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] (Bool × Bool → ℝ) :=
      { toFun := fun u x => u 0 + u 1 * (if x.1 then 1 else 0) + u 2 * (if x.2 then 1 else 0)
        map_add' := by
          intro u v
          funext x
          simp only [PiLp.add_apply, Pi.add_apply]
          ring
        map_smul' := by
          intro c u
          funext x
          simp only [PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    have hJ : ∀ u x, J u x =
        u 0 + u 1 * (if x.1 then 1 else 0) + u 2 * (if x.2 then 1 else 0) := fun _ _ => rfl
    have hk : J (EuclideanSpace.single 0 1) = 1 := by
      funext x
      simp [hJ]
    have hnorm : OMA.S_mo_440201.Normalized J := by
      refine ⟨?_, fun x => ?_, (false, false), EuclideanSpace.single 0 1, hk, fun u => ?_⟩
      · refine (injective_iff_map_eq_zero J).mpr fun u hu => ?_
        have h00 := congrFun hu (false, false)
        have h10 := congrFun hu (true, false)
        have h01 := congrFun hu (false, true)
        simp [hJ] at h00 h10 h01
        ext i
        fin_cases i
        · show u 0 = 0
          linarith
        · show u 1 = 0
          linarith
        · show u 2 = 0
          linarith
      · exact ((LinearMap.proj x).comp J).continuous_of_finiteDimensional
      · rw [EuclideanSpace.inner_single_left]
        simp [hJ]
    have hee : J (EuclideanSpace.single 1 1) * J (EuclideanSpace.single 1 1) =
        J (EuclideanSpace.single 1 1) := by
      funext ⟨a, b⟩
      cases a <;> simp [hJ]
    have hpow : ∀ n : ℕ, J (EuclideanSpace.single 1 1) ^ (n + 1) = J (EuclideanSpace.single 1 1) := by
      intro n
      induction n with
      | zero => exact pow_one _
      | succ n ih => rw [pow_succ, ih, hee]
    refine ⟨J, hnorm, Algebra.adjoin ℝ {J (EuclideanSpace.single 1 1)}, ?_,
      J (EuclideanSpace.single 1 1), Algebra.subset_adjoin (Set.mem_singleton _), ?_⟩
    · intro f hf
      have hf' : f ∈ Submodule.span ℝ
          (↑(Submonoid.closure {J (EuclideanSpace.single 1 1)}) : Set (Bool × Bool → ℝ)) := by
        rw [← Algebra.adjoin_eq_span]
        exact hf
      refine Submodule.span_le.mpr ?_ hf'
      intro g hg
      obtain ⟨n, rfl⟩ := Submonoid.mem_closure_singleton.mp hg
      rcases n with _ | n
      · rw [pow_zero]
        exact ⟨_, hk⟩
      · rw [hpow n]
        exact ⟨_, rfl⟩
    · intro hm
      obtain ⟨u, hu⟩ := hm (J (EuclideanSpace.single 2 1)) ⟨_, rfl⟩
      have h00 := congrFun hu (false, false)
      have h10 := congrFun hu (true, false)
      have h01 := congrFun hu (false, true)
      have h11 := congrFun hu (true, true)
      simp [hJ] at h00 h10 h01 h11
      linarith
