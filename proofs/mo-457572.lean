import OMAStatements.S_mo_457572
import Mathlib

/-!
Delete coefficients at multiples of the auxiliary prime and extend the
character by zero there. At level zero the recurrence condition is vacuous.
-/

open OMA.S_mo_457572 in
theorem OMA.solution : type_of% @OMA.S_mo_457572.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R _ p N D F η ht hc l hl hd he
    have e := hc l hl hd
    rw [he, Int.cast_neg, Int.cast_one, neg_one_mul] at e
    apply ht
    linear_combination -e
  · intro R _ p N q F hp hq _ hne
    have nd : ¬ q ∣ p := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
    let G : HidaEigenform R p (N*q) :=
      { coeff := fun n => if q ∣ n then 0 else F.coeff n
        nebentypus := F.nebentypus
        coeff_one := by simp [hq.not_dvd_one, F.coeff_one]
        coeff_mul_coprime := by
          intro a b hab
          simp only [F.coeff_mul_coprime hab, hq.dvd_mul]
          by_cases ha : q ∣ a <;> by_cases hb : q ∣ b <;> simp [ha,hb]
        hecke_prime_pow := by
          intro l hl hn r
          have h : ¬ q ∣ l := by
            intro d
            have := (Nat.prime_dvd_prime_iff_eq hq hl).mp d
            subst l
            exact hn (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
          have hh (k : ℕ) : ¬ q ∣ l^k := fun d => h (hq.dvd_of_dvd_pow d)
          have hnp : ¬ l ∣ N*p := fun d => hn (by rw [mul_right_comm]; exact dvd_mul_of_dvd_left d _)
          rw [if_neg (hh _), if_neg h, if_neg (hh _), if_neg (hh _)]
          exact F.hecke_prime_pow hl hnp r
        p_ordinary := by rw [if_neg nd]; exact F.p_ordinary }
    refine ⟨G, fun n hn => if_pos hn, ?_⟩
    constructor
    · rintro ⟨D,η,⟨h1,hm,hz,hs,hi⟩,hc⟩
      let χ := fun n => if q ∣ n then (0 : ℤ) else η n
      refine ⟨D*q,χ,⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp [χ,hq.not_dvd_one,h1]
      · intro a b
        simp only [χ, hm, hq.dvd_mul]
        by_cases ha : q ∣ a <;> by_cases hb : q ∣ b <;> simp [ha,hb]
      · intro n hn
        by_cases h : q ∣ n
        · exact if_pos h
        rw [Nat.coprime_mul_iff_right] at hn
        exact (if_neg h).trans (hz n (fun c => hn ⟨c,(hq.coprime_iff_not_dvd.mpr h).symm⟩))
      · intro n hn
        rw [Nat.coprime_mul_iff_right] at hn
        unfold χ
        rw [if_neg (hq.coprime_iff_not_dvd.mp hn.2.symm)]
        exact hs n hn.1
      · intro M
        obtain ⟨l,hl,hp',hd,he⟩ := hi (M+q)
        have h : ¬ q ∣ l := fun d => by
          have := (Nat.prime_dvd_prime_iff_eq hq hp').mp d
          omega
        exact ⟨l,by omega,hp',fun d => (hp'.dvd_mul.mp d).elim hd
          (fun e => by have := Nat.le_of_dvd hq.pos e; omega),(if_neg h).trans he⟩
      · intro l hl hn
        have h : ¬ q ∣ l := fun d => by
          have e := (Nat.prime_dvd_prime_iff_eq hq hl).mp d
          apply hn
          rw [← e]
          exact dvd_mul_left _ _
        have hd : ¬ l ∣ D := fun d => hn (dvd_mul_of_dvd_left d _)
        simpa only [χ,G,if_neg h] using hc l hl hd
    · rintro ⟨D,η,hη,hc⟩
      refine ⟨D,η,hη,fun l hl hd => ?_⟩
      by_cases h : q ∣ l
      · simp [G,h]
      · simpa only [G,if_neg h] using hc l hl hd
  · intro p hp
    obtain ⟨q,hq,hprime⟩ := Nat.exists_infinite_primes (p+1)
    have nd : ¬ q ∣ p := fun h => by have := Nat.le_of_dvd hp.pos h; omega
    let G : HidaEigenform ℤ p 0 :=
      { coeff := fun n => if q ∣ n then 0 else 1
        nebentypus := fun _ => 0
        coeff_one := if_neg hprime.not_dvd_one
        coeff_mul_coprime := by
          intro a b _
          simp only [hprime.dvd_mul]
          by_cases ha : q ∣ a <;> by_cases hb : q ∣ b <;> simp [ha,hb]
        hecke_prime_pow := by intro l _ h; simp at h
        p_ordinary := by simp [nd] }
    refine ⟨0,G,⟨q,hprime.pos,if_pos (dvd_refl q)⟩,?_⟩
    rintro ⟨D,η,hη,hc⟩
    obtain ⟨l,hl,hlp,hd,he⟩ := hη.2.2.2.2 q
    have h : ¬ q ∣ l := fun d => hl.ne ((Nat.prime_dvd_prime_iff_eq hprime hlp).mp d)
    have := hc l hlp hd
    norm_num [G,h,he] at this
