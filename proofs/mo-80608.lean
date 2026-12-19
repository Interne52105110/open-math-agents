import OMAStatements.S_mo_80608
import Mathlib

/-!
Frobenius embeds sections into the kernel. Multiply p-th powers by the first
p minus one positive powers of x. The operator x times the derivation
separates the resulting summands by their distinct nonzero eigenvalues.
-/

open OMA.S_mo_80608 Module LinearMap in
theorem OMA.solution : type_of% @OMA.S_mo_80608.main := by
  intro k K I _ _ _ p hp _ _ _ A h hh x hx δ dx n fd ff M E
  let D := KaehlerDifferential.D k K
  have powD (y : K) : D (y^p) = 0 := by
    rw [Derivation.leibniz_pow,← Nat.cast_smul_eq_nsmul K,CharP.cast_eq_zero K p,zero_smul]
  have smem (m : ℕ) (u : K) : u ∈ sec A h m ↔ ∀ i, h i ^ m * u ∈ A i := by
    unfold sec
    rw [Submodule.mem_iInf]
    rfl
  have localD (w) (hw : w ∈ E) (i : I) : ∃ f ∈ A i, h i ^ M • w = D f := by
    obtain ⟨y,rfl⟩ := hw
    refine ⟨h i ^ M * y.val, ((smem _ _).mp y.property i),?_⟩
    change h i ^ M • D y.val = D _
    have z : D (h i ^ M) = 0 := by
      rw [show M = (n+1)*p from Nat.mul_comm _ _,pow_mul,powD]
    rw [Derivation.leibniz,z,smul_zero,add_zero]
  have incl : E ≤ forms A h M := by
    intro w hw
    unfold forms
    rw [Submodule.mem_iInf]
    intro i
    obtain ⟨f,hf,e⟩ := localD w hw i
    change h i ^ M • w ∈ loc (A i)
    rw [e]
    exact Submodule.subset_span (R := A i)
      (s := Set.range fun b : A i => D b.val) ⟨⟨f,hf⟩,rfl⟩
  have dim {U V : Type} [AddCommGroup U] [Module k U] [FiniteDimensional k U]
      [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      (j : U →+ V) (inj : ∀ u, j u = 0 → u = 0)
      (sm : ∀ (r : k) u, j (r • u) = r^p • j u) : finrank k U ≤ finrank k V := by
    have li := (Module.finBasis k U).linearIndependent.map_of_surjective_injectiveₛ
      (frobeniusEquiv k p) j (frobeniusEquiv k p).surjective
      ((injective_iff_map_eq_zero j).mpr inj) sm
    simpa using li.fintype_card_le_finrank
  have fm (y : sec A h (n+1)) : y.val^p ∈ sec A h M := by
    apply (smem _ _).mpr
    intro i
    rw [show M = (n+1)*p from Nat.mul_comm _ _,pow_mul,← mul_pow]
    exact (A i).pow_mem ((smem _ _).mp y.property i) _
  have kerDim : finrank k (sec A h (n+1)) ≤ finrank k (LinearMap.ker (diff A h M)) := by
    let j : sec A h (n+1) →+ LinearMap.ker (diff A h M) := {
      toFun := fun y => ⟨⟨y.val^p,fm y⟩,powD y.val⟩
      map_zero' := Subtype.ext (Subtype.ext (zero_pow hp.out.ne_zero))
      map_add' := fun a b => Subtype.ext (Subtype.ext (add_pow_char a.val b.val p)) }
    apply dim j
    · intro u e
      exact Subtype.ext (eq_zero_of_pow_eq_zero
        (show u.val^p = 0 from congrArg (fun z : LinearMap.ker (diff A h M) => z.val.val) e))
    · intro r u
      apply Subtype.ext
      apply Subtype.ext
      change (r • u.val)^p = r^p • u.val^p
      rw [Algebra.smul_def,Algebra.smul_def,mul_pow,map_pow]
  have rank := (diff A h M).finrank_range_add_finrank_ker
  refine ⟨localD,?_,Submodule.finrank_mono incl,
    le_trans (Nat.add_le_add_left kerDim _) rank.le⟩
  let J := Fin (p-1)
  let U := J → sec A h n
  let term (u : U) (j : J) := x^(j.val+1) * (u j).val^p
  let S (u : U) := ∑ j, term u j
  have mem (u : U) : S u ∈ sec A h M := by
    apply Submodule.sum_mem
    intro j _
    apply (smem _ _).mpr
    intro i
    have ax : h i * x ∈ A i := by
      have a : h i ^ 1 * x ∈ A i := (smem _ _).mp hx i
      rwa [pow_one] at a
    have ay : h i ^ n * (u j).val ∈ A i := (smem _ _).mp (u j).property i
    have e : M = (p-(j.val+1))+(j.val+1)+n*p := by
      have hj := j.isLt
      dsimp [M]
      rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm p n]
      omega
    rw [e,pow_add,pow_add,pow_mul]
    unfold term
    rw [show h i ^ (p-(j.val+1)) * h i ^ (j.val+1) * (h i ^ n)^p *
        (x^(j.val+1) * (u j).val^p) =
        h i ^ (p-(j.val+1)) * (h i*x)^(j.val+1) * (h i^n*(u j).val)^p by
          simp only [mul_pow]; ring]
    exact (A i).mul_mem ((A i).mul_mem ((A i).pow_mem (hh i) _) ((A i).pow_mem ax _))
      ((A i).pow_mem ay _)
  let F : U →+ E := {
    toFun := fun u => ⟨D (S u),⟨⟨_,mem u⟩,rfl⟩⟩
    map_zero' := by
      apply Subtype.ext
      change D (S 0) = 0
      have z : S 0 = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        change x^(j.val+1) * (0:K)^p = 0
        rw [zero_pow hp.out.ne_zero,mul_zero]
      rw [z,map_zero]
    map_add' := by
      intro u v
      apply Subtype.ext
      change D (S (u+v)) = D (S u) + D (S v)
      rw [← map_add]
      apply congrArg D
      unfold S
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      change x^(j.val+1) * ((u j).val + (v j).val)^p = _
      rw [add_pow_char _ _ p,mul_add] }
  suffices h : finrank k U ≤ finrank k E by
    simpa [U,J,finrank_pi_fintype] using h
  apply dim F
  · intro u e
    let T : Module.End k K := x • δ.toLinearMap
    let μ (j : J) := ((j.val+1:ℕ):k)
    have small (j : J) : j.val+1 < p := by have := j.isLt; omega
    have mi : Function.Injective μ := by
      intro i j h
      exact Fin.ext (Nat.succ.inj (CharP.natCast_injOn_Iio k p (small i) (small j) h))
    have ev (j : J) : T (term u j) = μ j • term u j := by
      change x * δ (x^(j.val+1) * (u j).val^p) = _
      rw [Derivation.leibniz,Derivation.leibniz_pow,Derivation.leibniz_pow,dx]
      rw [nsmul_eq_mul,nsmul_eq_mul,CharP.cast_eq_zero K p]
      unfold μ term
      simp only [smul_eq_mul,Nat.add_sub_cancel,pow_succ]
      rw [Algebra.smul_def,map_natCast]
      ring
    have z : D (S u) = 0 := congrArg Subtype.val e
    have zs : ∑ j, μ j • term u j = 0 := by
      simp_rw [← ev]
      rw [← map_sum]
      change x * δ (S u) = 0
      rw [← Derivation.liftKaehlerDifferential_comp_D]
      change x * δ.liftKaehlerDifferential (D (S u)) = 0
      rw [z,map_zero,mul_zero]
    have ind := T.eigenspaces_iSupIndep.comp mi
    have each := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp ind Finset.univ
      (fun j => μ j • term u j) (fun j _ =>
        (T.eigenspace (μ j)).smul_mem _ (Module.End.mem_eigenspace_iff.mpr (ev j))) zs
    funext j
    have mn : μ j ≠ 0 := by
      intro h
      have a := CharP.natCast_injOn_Iio k p (small j) hp.out.pos (h.trans Nat.cast_zero.symm)
      omega
    have xn : x ≠ 0 := by intro h; rw [h,map_zero] at dx; exact zero_ne_one dx
    have a := (smul_eq_zero.mp (each j (Finset.mem_univ _))).resolve_left mn
    exact Subtype.ext (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp a).resolve_left (pow_ne_zero _ xn)))
  · intro r u
    apply Subtype.ext
    change D (S (r • u)) = r^p • D (S u)
    rw [← Derivation.map_smul]
    apply congrArg D
    unfold S
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change x^(j.val+1) * (r • (u j).val)^p = r^p • (x^(j.val+1)*(u j).val^p)
    rw [Algebra.smul_def,Algebra.smul_def,mul_pow,map_pow]
    ring
