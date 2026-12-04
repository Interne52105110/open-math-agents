import OMAStatements.S_mo_336668
import Mathlib

/-!
Take an ultrafilter `u` on `ℕ` finer than `atTop`, `p = u.map (a ↦ 4^a)`, `q = u.map (b ↦ 2·4^b)`,
and `S` the positive integers of even 2-adic valuation. The sum `4^a + 2·4^b` lies in `S` iff
`a ≤ b`. Hence `S ∈ p + q` (for each `a`, eventually in `b`) while `S ∉ q + p` (for each `b`,
eventually in `a` the sum is outside `S`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_336668.main := by
  have F1 : ∀ a b : ℕ, a ≤ b → ∃ c : ℕ, Even c ∧ 2 ^ c ∣ 2 ^ (2 * a) + 2 ^ (2 * b + 1) ∧
      ¬ 2 ^ (c + 1) ∣ 2 ^ (2 * a) + 2 ^ (2 * b + 1) := by
    intro a b hab
    refine ⟨2 * a, ⟨a, by ring⟩, ?_, ?_⟩
    · exact dvd_add dvd_rfl (pow_dvd_pow 2 (by omega))
    · intro h
      have h2 : 2 ^ (2 * a + 1) ∣ 2 ^ (2 * b + 1) := pow_dvd_pow 2 (by omega)
      have h3 : 2 ^ (2 * a + 1) ∣ 2 ^ (2 * a) := (Nat.dvd_add_left h2).mp h
      have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp h3
      omega
  have F2 : ∀ a b : ℕ, b < a → ∀ c : ℕ, Even c → 2 ^ c ∣ 2 ^ (2 * a) + 2 ^ (2 * b + 1) →
      ¬ 2 ^ (c + 1) ∣ 2 ^ (2 * a) + 2 ^ (2 * b + 1) → False := by
    intro a b hab c hc h1 h2
    have d1 : 2 ^ (2 * b + 1) ∣ 2 ^ (2 * a) + 2 ^ (2 * b + 1) :=
      dvd_add (pow_dvd_pow 2 (by omega)) dvd_rfl
    have d2 : ¬ 2 ^ (2 * b + 2) ∣ 2 ^ (2 * a) + 2 ^ (2 * b + 1) := by
      intro h
      have h3 : 2 ^ (2 * b + 2) ∣ 2 ^ (2 * b + 1) :=
        (Nat.dvd_add_right (pow_dvd_pow 2 (by omega))).mp h
      have := (Nat.pow_dvd_pow_iff_le_right (by norm_num : 1 < 2)).mp h3
      omega
    obtain ⟨t, ht⟩ := hc
    rcases lt_trichotomy c (2 * b + 1) with hlt | heq | hgt
    · exact h2 (dvd_trans (pow_dvd_pow 2 (by omega)) d1)
    · omega
    · exact d2 (dvd_trans (pow_dvd_pow 2 (by omega)) h1)
  let u : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have hu : (u : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le _
  let e : ℕ → ℕ+ := fun a => ⟨2 ^ (2 * a), by positivity⟩
  let o : ℕ → ℕ+ := fun b => ⟨2 ^ (2 * b + 1), by positivity⟩
  let S : Set ℕ+ := {s | ∃ c : ℕ, Even c ∧ 2 ^ c ∣ (s : ℕ) ∧ ¬ 2 ^ (c + 1) ∣ (s : ℕ)}
  refine ⟨u.map e, u.map o, fun h => ?_⟩
  have hA : S ∈ (u.map e).bind (fun n => (u.map o).map (fun m => n + m)) := by
    show {a | {b | e a + o b ∈ S} ∈ u} ∈ u
    apply Filter.univ_mem'
    intro a
    have hm : {b : ℕ | a ≤ b} ∈ u := hu (Filter.mem_atTop a)
    exact Filter.mem_of_superset hm (fun b hb => F1 a b hb)
  have hB : S ∉ (u.map o).bind (fun m => (u.map e).map (fun n => n + m)) := by
    show {b | {a | e a + o b ∈ S} ∈ u} ∉ u
    intro hmem
    obtain ⟨b, hb⟩ := Filter.nonempty_of_mem hmem
    have hi : {a | e a + o b ∈ S} ∩ {a | b < a} ∈ u :=
      Filter.inter_mem hb (hu (Filter.Ioi_mem_atTop b))
    obtain ⟨a, ha1, ha2⟩ := Filter.nonempty_of_mem hi
    obtain ⟨c, hc, h1, h2⟩ := ha1
    exact F2 a b ha2 c hc h1 h2
  rw [h] at hA
  exact hB hA
