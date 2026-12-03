import OMAStatements.S_mo_373181
import Mathlib

/-!
The images of `ι ζ` under `σ` and `τ` are powers `(ι ζ) ^ a`, `(ι ζ) ^ b` with `a, b < n`.
By injectivity `zp = ζ ^ a` and `zq = ζ ^ b`. Reductions of `ζ` stay primitive `n`-th roots
(cyclotomic polynomial, `n` invertible), so `a = p % n` and `b = q % n`, hence `a = b`.
Since `ι ζ` generates the cyclotomic extension, `σ = τ`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_373181.main := by
  intro R L S U _ _ _ _ _ _ n p q _ _ ι redP redQ ζ zp zq σ τ hζ hζL hS hU hzp hzq hι hP hQ hpq
  have hn : 0 < n := NeZero.pos n
  have prim : ∀ (K : Type _) [Field K] (f : R →+* K), IsUnit (n : K) →
      IsPrimitiveRoot (f ζ) n := by
    intro K _ f hK
    have : NeZero (n : K) := ⟨hK.ne_zero⟩
    have h1 := (hζ.isRoot_cyclotomic hn).map (f := f)
    rw [Polynomial.map_cyclotomic] at h1
    exact Polynomial.isRoot_cyclotomic_iff.mp h1
  have prim2 : ∀ (K : Type _) [Field K] (f : R →+* K), IsUnit (n : K) →
      IsPrimitiveRoot (f ζ) n := by
    intro K _ f hK
    have : NeZero (n : K) := ⟨hK.ne_zero⟩
    have h1 := (hζ.isRoot_cyclotomic hn).map (f := f)
    rw [Polynomial.map_cyclotomic] at h1
    exact Polynomial.isRoot_cyclotomic_iff.mp h1
  have key2 : ∀ (K : Type _) [Field K] (f : R →+* K) (a m : ℕ), IsPrimitiveRoot (f ζ) n →
      a < n → f ζ ^ a = f ζ ^ m → a = m % n := by
    intro K _ f a m h ha hm
    apply h.pow_inj ha (Nat.mod_lt _ hn)
    rw [hm, h.eq_orderOf, pow_mod_orderOf]
  have expo : ∀ (φ : L ≃ₐ[ℚ] L) (z : R), ι z = φ (ι ζ) →
      ∃ a < n, (ι ζ) ^ a = φ (ι ζ) ∧ z = ζ ^ a := by
    intro φ z hz
    have h1 : (φ (ι ζ)) ^ n = 1 := by
      rw [← map_pow, hζL.pow_eq_one, map_one]
    obtain ⟨a, ha, ha2⟩ := hζL.eq_pow_of_pow_eq_one h1
    refine ⟨a, ha, ha2, hι ?_⟩
    rw [map_pow, hz, ha2]
  have key : ∀ (K : Type _) [Field K] (f : R →+* K) (a m : ℕ), IsPrimitiveRoot (f ζ) n →
      a < n → f ζ ^ a = f ζ ^ m → a = m % n := by
    intro K _ f a m h ha hm
    apply h.pow_inj ha (Nat.mod_lt _ hn)
    rw [hm, h.eq_orderOf, pow_mod_orderOf]
  obtain ⟨a, ha, hσ, hza⟩ := expo σ zp hzp
  obtain ⟨b, hb, hτ, hzb⟩ := expo τ zq hzq
  have e1 : a = p % n := key S redP a p (prim S redP hS) ha (by rw [← map_pow, ← hza, hP])
  have e2 : b = q % n := key2 U redQ b q (prim2 U redQ hU) hb (by rw [← map_pow, ← hzb, hQ])
  have hab : a = b := by rw [e1, e2]; exact hpq
  have heq : σ (ι ζ) = τ (ι ζ) := by rw [← hσ, ← hτ, hab]
  have htop := IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) hζL
  have hh : (σ : L →ₐ[ℚ] L) = (τ : L →ₐ[ℚ] L) :=
    AlgHom.ext_of_adjoin_eq_top htop (Set.eqOn_singleton.mpr heq)
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hh x
