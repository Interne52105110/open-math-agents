import OMAStatements.S_mo_424719
import Mathlib

/-!
Flatness over the PID ℤ is torsion-freeness. For a domain chart ring A in which every
prime q is nonzero and a nonzero equation s, the quotient A/sA is torsion-free iff s is
regular on every fiber A/qA (induction on the prime factorisation of the scalar).
The node chart ℤ[u,v]/(uv - p) is a domain since uv - p is a primitive linear polynomial
in v over ℤ[u]. The specific cases follow from explicit computations.
-/

open Polynomial OMA.S_mo_424719 in
theorem OMA.solution : type_of% @OMA.S_mo_424719.main := by
  intro p hp
  have hflat' : ∀ (A : Type) [CommRing A] (s : A), Module.Flat ℤ (Cut s) ↔
      ∀ (n : ℤ) (y : A), s ∣ (n : A) * y → n = 0 ∨ s ∣ y := by
    intro A _ s
    have hsm : ∀ (n : ℤ) (y : A), n • (Ideal.Quotient.mk (Ideal.span {s}) y : Cut s) =
        Ideal.Quotient.mk (Ideal.span {s}) ((n : A) * y) := by
      intro n y
      rw [map_mul, map_intCast, zsmul_eq_mul]
    have e1 : Module.Flat ℤ (Cut s) ↔ Module.IsTorsionFree ℤ (Cut s) :=
      ⟨fun _ => inferInstance, fun _ => inferInstance⟩
    rw [e1, Module.isTorsionFree_iff_smul_eq_zero]
    constructor
    · intro h n y hy
      rcases h n (Ideal.Quotient.mk _ y) (by
          rw [hsm]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr hy)) with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
    · intro h n m hm
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [hsm, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hm
      rcases h n y hm with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr h0))
  have key : ∀ (A : Type) [CommRing A] [IsDomain A] (s : A), s ≠ 0 →
      (∀ q : ℕ, q.Prime → (q : A) ≠ 0) →
      ((∀ (n : ℤ) (y : A), s ∣ (n : A) * y → n = 0 ∨ s ∣ y) ↔
        (∀ q : ℕ, q.Prime → ∀ g : A, (q : A) ∣ s * g → (q : A) ∣ g)) := by
    intro A _ _ s hs hq
    constructor
    · intro h q hqp g hg
      obtain ⟨k, hk⟩ := hg
      rcases h q k (by rw [Int.cast_natCast, ← hk]; exact dvd_mul_right s g) with h0 | h0
      · exact absurd (by exact_mod_cast h0 : q = 0) hqp.ne_zero
      · obtain ⟨w, hw⟩ := h0
        refine ⟨w, mul_left_cancel₀ hs ?_⟩
        rw [hk, hw]
        ring
    · intro h n
      induction n using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => intro _ _; exact Or.inl rfl
      | h₂ u hu =>
        intro y hy
        right
        rcases Int.isUnit_iff.mp hu with rfl | rfl <;> simpa using hy
      | h₃ a p ha hp ih =>
        intro y hy
        right
        obtain ⟨u, hu⟩ := Int.dvd_natAbs.mpr (dvd_refl p)
        have hu' : (p.natAbs : A) = (p : A) * (u : A) := by
          rw [← Int.cast_natCast, hu, Int.cast_mul]
        have hd : s ∣ (p.natAbs : A) * ((a : A) * y) :=
          hy.trans ⟨(u : A), by rw [hu', Int.cast_mul]; ring⟩
        have hqp : p.natAbs.Prime := Int.prime_iff_natAbs_prime.mp hp
        obtain ⟨z, hz⟩ := hd
        obtain ⟨z', hz'⟩ := h _ hqp z ⟨(a : A) * y, hz.symm⟩
        have hay : (a : A) * y = s * z' := mul_left_cancel₀ (hq _ hqp) (by rw [hz, hz']; ring)
        exact (ih y ⟨z', hay⟩).resolve_left ha
  have hfib : ∀ (A : Type) [CommRing A] (s : A), RegularOnClosedFibers s ↔
      ∀ q : ℕ, q.Prime → ∀ g : A, (q : A) ∣ s * g → (q : A) ∣ g := by
    intro A _ s
    refine forall_congr' fun q => imp_congr_right fun _ => ?_
    constructor
    · intro h g hg
      have := h (Ideal.Quotient.mk _ g) (by
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
        exact hg)
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)
    · intro h g hg
      obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective g
      rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hg
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (h g hg))
  have hreg : ∀ (A : Type) [CommRing A] [IsDomain A] (s : A), s ≠ 0 → RegularEquation s :=
    fun A _ _ s hs g h => (mul_eq_zero.mp h).resolve_left hs
  have hne : ∀ (A : Type) [CommRing A] [Nontrivial A] (s : A), RegularEquation s → s ≠ 0 :=
    fun A _ _ s h hs => one_ne_zero (h 1 (by rw [hs, zero_mul]))
  have F : ∀ (A : Type) [CommRing A] [IsDomain A] (s : A), s ≠ 0 →
      (∀ q : ℕ, q.Prime → (q : A) ≠ 0) →
      (Module.Flat ℤ (Cut s) ↔ RegularOnClosedFibers s) := by
    intro A _ _ s hs hq
    rw [hflat', key A s hs hq, hfib]
  -- the node chart
  have e : (C (X : Line) * X - C (C (p : ℤ)) : Plane) = C X * X + C (-C (p : ℤ)) := by
    rw [map_neg, sub_eq_add_neg]
  have hprime : Prime (C (X : Line) * X - C (C (p : ℤ)) : Plane) := by
    rw [e]
    apply UniqueFactorizationMonoid.irreducible_iff_prime.mp
    apply irreducible_C_mul_X_add_C X_ne_zero
    rw [irreducible_X.isRelPrime_iff_not_dvd, X_dvd_iff]
    simpa using hp.ne_zero
  have hdom : IsDomain (NodeChart p) :=
    (Ideal.Quotient.isDomain_iff_prime _).mpr
      ((Ideal.span_singleton_prime hprime.ne_zero).mpr hprime)
  have hdeg : (C (X : Line) * X - C (C (p : ℤ)) : Plane).natDegree = 1 := by
    rw [e, natDegree_add_C, natDegree_C_mul_X _ X_ne_zero]
  have hc : ∀ c : ℤ, c ≠ 0 → (Ideal.Quotient.mk _ (C (C c)) : NodeChart p) ≠ 0 := by
    intro c hc0 h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    have := natDegree_le_of_dvd h (C_ne_zero.mpr (C_ne_zero.mpr hc0))
    rw [hdeg, natDegree_C] at this
    omega
  have hqNode : ∀ q : ℕ, q.Prime → (q : NodeChart p) ≠ 0 := by
    intro q hq
    have := hc q (by exact_mod_cast hq.ne_zero)
    simpa only [map_natCast] using this
  have hqLine : ∀ q : ℕ, q.Prime → (q : Line) ≠ 0 :=
    fun q hq => Nat.cast_ne_zero.mpr hq.ne_zero
  have hcp : ¬ (C (X : Line) * X - C (C (p : ℤ)) : Plane) ∣ C X * X := by
    intro h
    apply hc p (by exact_mod_cast hp.ne_zero)
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    have := dvd_sub h (dvd_refl (C (X : Line) * X - C (C (p : ℤ)) : Plane))
    rwa [sub_sub_cancel] at this
  have hu : (Ideal.Quotient.mk _ (C X) : NodeChart p) ≠ 0 := by
    intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    exact hcp (dvd_mul_of_dvd_left h X)
  have hv : (Ideal.Quotient.mk _ X : NodeChart p) ≠ 0 := by
    intro h
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
    exact hcp (dvd_mul_of_dvd_right h (C X))
  -- explicit equations
  have e100 : eqOnZero p 1 0 0 = 1 := by simp [eqOnZero]
  have e010 : eqOnZero p 0 1 0 = C (p : ℤ) * X ^ 2 := by simp [eqOnZero]
  have e001 : eqOnZero p 0 0 1 = X := by simp [eqOnZero]
  have t100 : eqOnTwo p 1 0 0 = (Ideal.Quotient.mk _ (C X) : NodeChart p) := by simp [eqOnTwo]
  have t010 : eqOnTwo p 0 1 0 = (Ideal.Quotient.mk _ X : NodeChart p) := by simp [eqOnTwo]
  have t001 : eqOnTwo p 0 0 1 = 1 := by simp [eqOnTwo]
  have h010ne : eqOnZero p 0 1 0 ≠ 0 := by
    rw [e010]
    exact mul_ne_zero (C_ne_zero.mpr (by exact_mod_cast hp.ne_zero)) (pow_ne_zero 2 X_ne_zero)
  have nf : ¬ Module.Flat ℤ (Cut (eqOnZero p 0 1 0)) := by
    rw [hflat', e010]
    intro h
    rcases h p (X ^ 2) ⟨1, by rw [mul_one, Int.cast_natCast, map_natCast]⟩ with h0 | h0
    · exact hp.ne_zero (by exact_mod_cast h0)
    · obtain ⟨k, hk⟩ := h0
      have h1 : (1 : Line) = C (p : ℤ) * k :=
        mul_left_cancel₀ (pow_ne_zero 2 (X_ne_zero : (X : Line) ≠ 0)) (by linear_combination hk)
      have hu1 := IsUnit.of_mul_eq_one _ h1.symm
      rw [isUnit_C, Int.isUnit_iff] at hu1
      have := hp.two_le
      omega
  have eff100 : Effective p 1 0 0 :=
    ⟨hreg Line (eqOnZero p 1 0 0) (by rw [e100]; exact one_ne_zero),
      hreg Line (eqOnOne p 1 0 0) h010ne,
      hreg (NodeChart p) (eqOnTwo p 1 0 0) (by rw [t100]; exact hu)⟩
  have eff010 : Effective p 0 1 0 :=
    ⟨hreg Line (eqOnZero p 0 1 0) h010ne,
      hreg Line (eqOnOne p 0 1 0) (show eqOnZero p 1 0 0 ≠ 0 by rw [e100]; exact one_ne_zero),
      hreg (NodeChart p) (eqOnTwo p 0 1 0) (by rw [t010]; exact hv)⟩
  have eff001 : Effective p 0 0 1 :=
    ⟨hreg Line (eqOnZero p 0 0 1) (by rw [e001]; exact X_ne_zero),
      hreg Line (eqOnOne p 0 0 1) (show eqOnZero p 0 0 1 ≠ 0 by rw [e001]; exact X_ne_zero),
      hreg (NodeChart p) (eqOnTwo p 0 0 1) (by rw [t001]; simpa only [map_one] using hc 1 one_ne_zero)⟩
  have flatX : Module.Flat ℤ (Cut (eqOnZero p 0 0 1)) := by
    rw [e001, hflat']
    intro n y hy
    by_cases hn : n = 0
    · exact Or.inl hn
    · right
      refine (prime_X.dvd_or_dvd hy).resolve_left fun h => hn ?_
      simpa using X_dvd_iff.mp h
  have flat1 : Module.Flat ℤ (Cut (eqOnTwo p 0 0 1)) := by
    rw [t001, hflat']
    exact fun _ y _ => Or.inr (one_dvd y)
  refine ⟨⟨eff100, fun h => nf h.2.1⟩, ⟨eff010, fun h => nf h.1⟩, ⟨eff001, flatX, flatX, flat1⟩, ?_⟩
  rintro a b c ⟨h0, h1, h2⟩
  exact and_congr (F Line _ (hne Line _ h0) hqLine)
    (and_congr (F Line _ (hne Line _ h1) hqLine)
      (F (NodeChart p) _ (hne (NodeChart p) _ h2) hqNode))
