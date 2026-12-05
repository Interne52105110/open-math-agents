import OMAStatements.S_mo_28932
import Mathlib

/-!
Forward direction: take `a = 1` and the global section. Backward direction: the set of `a` over
whose basic open set the family `s` is represented is an ideal (glue with the idempotents
`φ a`, `φ (1 - a)`); it is contained in no maximal ideal, hence contains `1`. Uniqueness: if
`x` lies in every `p.map φ`, then the annihilator of `x` is contained in no maximal ideal `M`
(since every element of `M.map φ` is fixed by some `φ a`, `a ∈ M`), so `x = 0`.
-/

open OMA.S_mo_28932 in
theorem OMA.solution : type_of% @OMA.S_mo_28932.main := by
  intro A B _ _ _ _ s
  have F1 : ∀ (q : PrimeSpectrum A) (x y : B),
      residue q x = residue q y ↔ x - y ∈ q.asIdeal.map (algebraMap A B) :=
    fun q x y => Ideal.Quotient.eq
  have one_nm : ∀ q : PrimeSpectrum A, (1 : A) ∉ q.asIdeal :=
    fun q h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h)
  have Gm : ∀ (q : PrimeSpectrum A) (a : A), a ∉ q.asIdeal → ∀ y : B,
      algebraMap A B a * y - y ∈ q.asIdeal.map (algebraMap A B) := by
    intro q a ha y
    have h1 : 1 - a ∈ q.asIdeal := by
      have : a * (1 - a) ∈ q.asIdeal := by
        rw [mul_sub, mul_one, BooleanRing.mul_self, sub_self]
        exact q.asIdeal.zero_mem
      exact (q.isPrime.mem_or_mem this).resolve_left ha
    have e : algebraMap A B a * y - y = -(algebraMap A B (1 - a) * y) := by
      rw [map_sub, map_one]
      ring
    rw [e]
    exact neg_mem (Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ h1))
  have Hm : ∀ (q : PrimeSpectrum A) (a : A), a ∈ q.asIdeal → ∀ y : B,
      algebraMap A B a * y ∈ q.asIdeal.map (algebraMap A B) :=
    fun q a ha y => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)
  constructor
  · rintro ⟨b, hb, _⟩ p
    exact ⟨1, one_nm p, b, fun q _ => hb q⟩
  · intro h
    let J : Ideal A :=
      { carrier := {a | ∃ b : B, ∀ q : PrimeSpectrum A, a ∉ q.asIdeal → residue q b = s q}
        add_mem' := by
          rintro a a' ⟨b, hb⟩ ⟨b', hb'⟩
          refine ⟨algebraMap A B a * b + algebraMap A B (1 - a) * (algebraMap A B a' * b'),
            fun q hq => ?_⟩
          by_cases ha : a ∈ q.asIdeal
          · have ha' : a' ∉ q.asIdeal := fun h' => hq (q.asIdeal.add_mem ha h')
            have h1a : 1 - a ∉ q.asIdeal := fun h' => one_nm q (by
              have := q.asIdeal.add_mem h' ha
              rwa [sub_add_cancel] at this)
            rw [← hb' q ha', F1]
            have e : algebraMap A B a * b + algebraMap A B (1 - a) * (algebraMap A B a' * b') - b'
                = algebraMap A B a * b + (algebraMap A B (1 - a) * (algebraMap A B a' * b')
                  - algebraMap A B a' * b') + (algebraMap A B a' * b' - b') := by ring
            rw [e]
            exact Ideal.add_mem _ (Ideal.add_mem _ (Hm q a ha b) (Gm q _ h1a _)) (Gm q a' ha' b')
          · have h1 : 1 - a ∈ q.asIdeal := by
              have : a * (1 - a) ∈ q.asIdeal := by
                rw [mul_sub, mul_one, BooleanRing.mul_self, sub_self]
                exact q.asIdeal.zero_mem
              exact (q.isPrime.mem_or_mem this).resolve_left ha
            rw [← hb q ha, F1]
            have e : algebraMap A B a * b + algebraMap A B (1 - a) * (algebraMap A B a' * b') - b
                = (algebraMap A B a * b - b)
                  + algebraMap A B (1 - a) * (algebraMap A B a' * b') := by ring
            rw [e]
            exact Ideal.add_mem _ (Gm q a ha b) (Hm q _ h1 _)
        zero_mem' := ⟨0, fun q hq => absurd q.asIdeal.zero_mem hq⟩
        smul_mem' := by
          rintro c a ⟨b, hb⟩
          exact ⟨b, fun q hq => hb q (fun ha => hq (q.asIdeal.mul_mem_left c ha))⟩ }
    have hJ : J = ⊤ := by
      by_contra hJ
      obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
      obtain ⟨a, haM, hJa⟩ := h ⟨M, hM.isPrime⟩
      exact haM (hJM hJa)
    have h1 : (1 : A) ∈ J := by
      rw [hJ]
      exact Submodule.mem_top
    obtain ⟨b, hb⟩ := h1
    refine ⟨b, fun q => hb q (one_nm q), fun b' hb' => ?_⟩
    have hx : ∀ p : PrimeSpectrum A, b' - b ∈ p.asIdeal.map (algebraMap A B) :=
      fun p => (F1 p b' b).1 ((hb' p).trans (hb p (one_nm p)).symm)
    rw [← sub_eq_zero]
    by_contra hx0
    let Ann : Ideal A :=
      { carrier := {c | algebraMap A B c * (b' - b) = 0}
        add_mem' := fun {c d} (hc : algebraMap A B c * (b' - b) = 0)
            (hd : algebraMap A B d * (b' - b) = 0) =>
          show algebraMap A B (c + d) * (b' - b) = 0 by rw [map_add, add_mul, hc, hd, add_zero]
        zero_mem' := show algebraMap A B 0 * (b' - b) = 0 by rw [map_zero, zero_mul]
        smul_mem' := fun c d (hd : algebraMap A B d * (b' - b) = 0) =>
          show algebraMap A B (c • d) * (b' - b) = 0 by
            rw [smul_eq_mul, map_mul, mul_assoc, hd, mul_zero] }
    have hAnn : Ann ≠ ⊤ := by
      intro hA
      have h1 : algebraMap A B 1 * (b' - b) = 0 := (Ideal.eq_top_iff_one _).1 hA
      rw [map_one, one_mul] at h1
      exact hx0 h1
    obtain ⟨M, hM, hAM⟩ := Ideal.exists_le_maximal Ann hAnn
    have key : ∀ y ∈ M.map (algebraMap A B), ∃ a ∈ M, algebraMap A B a * y = y := by
      intro y hy
      change y ∈ Submodule.span B (algebraMap A B '' M) at hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨m, hm, rfl⟩ := hy
        exact ⟨m, hm, by rw [← map_mul, BooleanRing.mul_self]⟩
      | zero => exact ⟨0, M.zero_mem, mul_zero _⟩
      | add y z _ _ hy hz =>
        obtain ⟨a₁, ha₁, h₁⟩ := hy
        obtain ⟨a₂, ha₂, h₂⟩ := hz
        refine ⟨a₁ + a₂ + a₁ * a₂, M.add_mem (M.add_mem ha₁ ha₂) (M.mul_mem_right _ ha₁), ?_⟩
        have two : ∀ u : B, u + u = 0 := BooleanRing.add_self
        rw [map_add, map_add, map_mul]
        linear_combination (1 + algebraMap A B a₂) * h₁ + (1 + algebraMap A B a₁) * h₂
          + two (algebraMap A B a₂ * y) + two (algebraMap A B a₁ * z)
      | smul r y _ hy =>
        obtain ⟨a, ha, h⟩ := hy
        exact ⟨a, ha, by rw [smul_eq_mul, mul_left_comm, h]⟩
    obtain ⟨a, haM, ha⟩ := key _ (hx ⟨M, hM.isPrime⟩)
    have h1a : 1 - a ∈ Ann := by
      show algebraMap A B (1 - a) * (b' - b) = 0
      rw [map_sub, map_one, sub_mul, one_mul, ha, sub_self]
    have h1M := M.add_mem (hAM h1a) haM
    rw [sub_add_cancel] at h1M
    exact hM.ne_top ((Ideal.eq_top_iff_one _).2 h1M)
