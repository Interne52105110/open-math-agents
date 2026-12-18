import OMAStatements.S_mo_343502
import Mathlib

/-!
Central eigenspaces are invariant, hence the central action is scalar.
Restrict matrix coefficients to the factors to check rationality.
Conversely the product action descends because it kills the kernel.
-/

open OMA.S_mo_343502 in
theorem OMA.solution : type_of% @OMA.S_mo_343502.main := by
  intro Z D G _ _ _ V _ _ P _
  refine ⟨?_, ?_, ?_⟩
  · intro ρ hq hi
    have hn := hi.1
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv
    let A : Z →* Module.End ℂ V := (ρ.comp P.π).comp (MonoidHom.inl Z D)
    let σ : D →* Module.End ℂ V := (ρ.comp P.π).comp (MonoidHom.inr Z D)
    let c := fun z => l (A z v)
    have hc (z : Z) (x : V) : A z x = c z • x := by
      obtain ⟨a, ha⟩ := (A z).exists_eigenvalue
      have ht : (A z).eigenspace a = ⊤ := by
        apply Or.resolve_left (hi.2 _ ?_) ha
        intro g y hy
        obtain ⟨⟨w,d⟩, rfl⟩ := P.onto g
        have hcom : A z * ρ (P.π (w,d)) = ρ (P.π (w,d)) * A z := by
          change ρ (P.π (z,1)) * _ = _ * ρ (P.π (z,1))
          rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
          simp [Prod.mk_mul_mk, mul_comm z w]
        rw [Module.End.mem_eigenspace_iff] at hy ⊢
        change (A z * ρ (P.π (w,d))) y = _
        rw [hcom, Module.End.mul_apply, hy, map_smul]
      have he (y : V) : A z y = a • y :=
        Module.End.mem_eigenspace_iff.mp (by rw [ht]; exact Submodule.mem_top)
      unfold c
      rw [he x, he v, map_smul, hl, smul_eq_mul, mul_one]
    let m : Z →* ℂ :=
      { toFun := c
        map_one' := by simp [c, hl]
        map_mul' := by
          intro z w
          change l (A (z*w) v) = c z * c w
          rw [map_mul, Module.End.mul_apply, hc z, map_smul]
          rfl }
    let χ := m.toHomUnits
    have hr : Realizes P ρ χ σ := by
      intro z d x
      change ρ (P.π (z,d)) x = c z • σ d x
      rw [← hc]
      change _ = (ρ (P.π (z,1)) * ρ (P.π (1,d))) x
      rw [← map_mul, ← map_mul]
      simp
    refine ⟨χ, σ, ⟨?_, ?_, ⟨hn, ?_⟩, ?_⟩, hr⟩
    · obtain ⟨n,a,b,h⟩ := hq v l
      have he : (fun z => c z) = ∑ i, (b i).val 1 • (a i).val := by
        funext z
        change l (ρ (P.π (z,1)) v) = _
        simp [h, Finset.sum_apply, mul_comm]
      change (fun z => c z) ∈ P.rz
      rw [he]
      exact P.rz.sum_mem fun i _ => P.rz.smul_mem (a i).property _
    · intro x L
      obtain ⟨n,a,b,h⟩ := hq x L
      have he : (fun d => L (σ d x)) = ∑ i, (a i).val 1 • (b i).val := by
        funext d
        change L (ρ (P.π (1,d)) x) = _
        simp [h, Finset.sum_apply]
      rw [he]
      exact P.rd.sum_mem fun i _ => P.rd.smul_mem (b i).property _
    · intro W hw
      apply hi.2
      intro g x hx
      obtain ⟨⟨z,d⟩, rfl⟩ := P.onto g
      rw [hr]
      exact W.smul_mem _ (hw d x hx)
    · intro z d h x
      rw [← hr, h, map_one]
      rfl
  · intro χ σ h
    let T : Z × D →* Module.End ℂ V :=
      { toFun := fun p => (χ p.1 : ℂ) • σ p.2
        map_one' := by simp
        map_mul' := by
          rintro ⟨z,d⟩ ⟨w,b⟩
          ext x
          simp [mul_smul]
          exact smul_comm _ _ _ }
    have he (p q : Z × D) (hp : P.π p = P.π q) : T p = T q := by
      have ht : T (p * q⁻¹) = 1 := by
        apply LinearMap.ext
        exact h.2.2.2 _ _ (by change P.π (p * q⁻¹) = 1; simp [hp])
      rw [← one_mul (T q), ← ht, ← map_mul, inv_mul_cancel_right]
    choose s hs using P.onto
    let ρ : G →* Module.End ℂ V :=
      { toFun := fun g => T (s g)
        map_one' := (he _ 1 (by simp [hs])).trans (map_one T)
        map_mul' := fun g k => (he _ (s g * s k) (by simp [hs])).trans (map_mul T _ _) }
    have hr : Realizes P ρ χ σ := by
      intro z d x
      exact congrArg (fun t : Module.End ℂ V => t x) (he _ (z,d) (hs _))
    refine ⟨ρ, ⟨?_, ⟨h.2.2.1.1, ?_⟩, hr⟩, ?_⟩
    · intro v l
      refine ⟨1, fun _ => ⟨_, h.1⟩, fun _ => ⟨_, h.2.1 v l⟩, ?_⟩
      intro z d
      rw [hr, map_smul]
      simp
    · intro W hw
      apply h.2.2.1.2
      intro d x hx
      have hh := hw (P.π (1,d)) x hx
      rw [hr] at hh
      simpa using hh
    · rintro τ ⟨_, _, ht⟩
      apply MonoidHom.ext
      intro g
      obtain ⟨⟨z,d⟩, rfl⟩ := P.onto g
      exact LinearMap.ext fun x => (ht z d x).trans (hr z d x).symm
  · intro U _ _ _ ρ τ χ ψ σ δ hi hr ht e
    constructor
    · intro h
      constructor
      · have hn := hi.1
        obtain ⟨v,hv⟩ := exists_ne (0 : V)
        apply MonoidHom.ext
        intro z
        apply Units.ext
        apply smul_left_injective ℂ (show e v ≠ 0 by simpa using hv)
        have hh := h (P.π (z,1)) v
        rw [hr, ht] at hh
        simpa using hh
      · intro d x
        have hh := h (P.π (1,d)) x
        rw [hr, ht] at hh
        simpa using hh
    · rintro ⟨rfl,h⟩ g x
      obtain ⟨⟨z,d⟩, rfl⟩ := P.onto g
      rw [hr, ht, map_smul, h]
