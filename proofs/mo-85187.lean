import OMAStatements.S_mo_85187
import Mathlib

/-!
Expand the discriminant identity and track divisibility through the recursive divisions.
A remaining prime factor of the product would have to be both listed and unremoved.
-/

open OMA.S_mo_85187 in
theorem OMA.solution : type_of% @OMA.S_mo_85187.main := by
  have bez (A B x : ℤ) :
      (27 * B - 18 * A * x) * cubicVal A B x +
      (6 * A * x * x - 9 * B * x + 4 * A * A) * cubicDeriv A x = redDisc A B := by
    unfold cubicVal cubicDeriv redDisc
    ring
  have aux (p fuel n : ℕ) :
      stripPrimeAux p fuel n ∣ n ∧
      (n ≠ 0 → 2 ≤ p → n ≤ fuel → ¬ p ∣ stripPrimeAux p fuel n) ∧
      (∀ q, IsPrimeNat q → ¬ q ∣ p → q ∣ n → q ∣ stripPrimeAux p fuel n) := by
    induction fuel generalizing n with
    | zero =>
      rw [stripPrimeAux]
      exact ⟨dvd_refl _, fun _ _ _ => by omega, fun _ _ _ h => h⟩
    | succ k ih =>
      rw [stripPrimeAux]
      split
      · rename_i h
        obtain ⟨hp, hn, hd⟩ := h
        have eq := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)
        obtain ⟨a,b,c⟩ := ih (n / p)
        refine ⟨a.trans ⟨p, by rw [mul_comm]; exact eq.symm⟩, ?_, ?_⟩
        · intro _ _ hf
          refine b ?_ hp ?_
          · intro hz
            rw [hz, mul_zero] at eq
            exact hn eq.symm
          · have := Nat.div_lt_self (show 0 < n by omega) (show 1 < p by omega)
            omega
        · intro q hq hqp hqn
          apply c q hq hqp
          exact (hq.2 p (n / p) (eq.symm ▸ hqn)).resolve_left hqp
      · rename_i h
        exact ⟨dvd_refl _, fun hn hp _ hd => h ⟨hp, hn, Nat.mod_eq_zero_of_dvd hd⟩,
          fun _ _ _ hd => hd⟩
  have dvd (S : List ℕ) (n : ℕ) : stripPrimes S n ∣ n := by
    induction S generalizing n with
    | nil => exact dvd_refl _
    | cons p S ih => exact (ih (stripPrime p n)).trans (aux p n n).1
  have avoid (S : List ℕ) (n : ℕ) (hn : n ≠ 0) (hs : ∀ p ∈ S, 2 ≤ p) :
      ∀ p ∈ S, ¬ p ∣ stripPrimes S n := by
    induction S generalizing n with
    | nil => simp
    | cons p S ih =>
      intro q hq
      rcases List.mem_cons.mp hq with rfl | h
      · exact fun h => (aux q n n).2.1 hn (hs q (by simp)) le_rfl
          (h.trans (dvd S (stripPrime q n)))
      · exact ih (stripPrime p n) (ne_zero_of_dvd_ne_zero hn (aux p n n).1)
          (fun r hr => hs r (List.mem_cons_of_mem _ hr)) q h
  have prime (q : ℕ) (h : IsPrimeNat q) : Nat.Prime q := by
    rw [Nat.prime_iff]
    exact ⟨by have := h.1; omega, fun hu => by
      have := Nat.isUnit_iff.mp hu
      have := h.1
      omega, h.2⟩
  have mem (S : List ℕ) (n q : ℕ) (hs : ∀ p ∈ S, IsPrimeNat p)
      (hq : IsPrimeNat q) (hd : q ∣ n) (he : stripPrimes S n = 1) : q ∈ S := by
    induction S generalizing n with
    | nil =>
      change n = 1 at he
      exact False.elim ((prime q hq).not_dvd_one (he ▸ hd))
    | cons p S ih =>
      by_cases hp : q ∣ p
      · have eq := ((Nat.dvd_prime (prime p (hs p (by simp)))).mp hp).resolve_left (prime q hq).ne_one
        simp [eq]
      · exact List.mem_cons_of_mem _ (ih (stripPrime p n)
          (fun r hr => hs r (List.mem_cons_of_mem _ hr)) ((aux p n n).2.2 q hq hp hd) he)
  refine ⟨bez, ?_, ?_, dvd, avoid, mem, fun S => Nat.eq_one_of_dvd_one (dvd S 1), ?_, by decide⟩
  · intro A B x m h k
    rw [← bez A B x]
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_of_dvd_right k _)
  · intro A B u
    unfold weierstrassDisc redDisc weierstrassC4
    constructor <;> ring
  · intro S p n hp hs he
    have hn : n ≠ 0 := by
      intro hz
      subst n
      have hz' : stripPrimes S 0 = 0 := by
        clear hp hs he
        induction S with
        | nil => rfl
        | cons r S ih => exact ih
      exact zero_ne_one (hz'.symm.trans he)
    have hpn := mul_ne_zero (prime p (hs p hp)).ne_zero hn
    by_contra h
    obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd h
    refine avoid S _ hpn (fun r hr => (hs r hr).1) q ?_ hd
    rcases hq.dvd_mul.mp (hd.trans (dvd S _)) with hqp | hqn
    · have eq := ((Nat.dvd_prime (prime p (hs p hp))).mp hqp).resolve_left hq.ne_one
      rw [eq]
      exact hp
    · exact mem S n q hs ⟨hq.two_le, fun _ _ => hq.dvd_mul.mp⟩ hqn he