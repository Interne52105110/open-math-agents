import OMAStatements.S_mo_217540
import Mathlib

/-!
At each step the smaller prime is disjoint from the previous denominators. Its extension is prime and contracts to itself, so transitivity of localization applies.
-/

open OMA.S_mo_217540 in
theorem OMA.solution : type_of% @OMA.S_mo_217540.main := by
  intro R _ p qs hp
  have step (A : CommAlgCat R) (u v : PrimeSpectrum R) (hu : u ≤ v)
      [IsLocalization v.asIdeal.primeCompl A] :
      IsLocalization u.asIdeal.primeCompl (localizeStep A u) := by
    let P := u.asIdeal.map (algebraMap R A)
    have hd : Disjoint (v.asIdeal.primeCompl : Set R) (u.asIdeal : Set R) :=
      Set.disjoint_left.mpr fun _ h h' => h (hu h')
    have hP : P.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint v.asIdeal.primeCompl A _ u.isPrime hd
    have hc : P.comap (algebraMap R A) = u.asIdeal :=
      IsLocalization.under_map_of_isPrime_disjoint v.asIdeal.primeCompl A u.isPrime hd
    have he : stepDenominators A u = P.primeCompl :=
      Submonoid.closure_eq P.primeCompl
    have aux (N : Submonoid A) (hn : N = P.primeCompl) :
        let _ : Algebra R (Localization N) :=
          ((algebraMap A (Localization N)).comp (algebraMap R A)).toAlgebra
        IsLocalization u.asIdeal.primeCompl (Localization N) := by
      subst N
      have go (T : Type) [CommSemiring T] [Algebra A T] [Algebra R T]
          [IsLocalization P.primeCompl T]
          (ha : algebraMap R T = (algebraMap A T).comp (algebraMap R A)) :
          IsLocalization u.asIdeal.primeCompl T := by
        have : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq' ha
        have ht := IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
          v.asIdeal.primeCompl T P
        have heq : u.asIdeal.primeCompl = (P.comap (algebraMap R A)).primeCompl := by
          ext x
          change x ∉ u.asIdeal ↔ x ∉ P.comap (algebraMap R A)
          rw [hc]
        rw [heq]
        exact ht
      let _ : Algebra R (Localization P.primeCompl) :=
        ((algebraMap A (Localization P.primeCompl)).comp (algebraMap R A)).toAlgebra
      exact go (Localization P.primeCompl) rfl
    exact aux _ he
  have loc : IsLocalization p.asIdeal.primeCompl (iteratedLocalization p qs) := by
    induction qs generalizing p with
    | nil =>
      rw [iteratedLocalization]
      exact inferInstanceAs (IsLocalization p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal))
    | cons q qs ih =>
      rw [List.pairwise_cons] at hp
      have := ih q hp.2
      rw [iteratedLocalization]
      exact step _ p q (hp.1 q (by simp))
  exact ⟨IsLocalization.algEquiv p.asIdeal.primeCompl _ _⟩
