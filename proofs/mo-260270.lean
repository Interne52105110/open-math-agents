import OMAStatements.S_mo_260270
import Mathlib

/-!
A subgroup all of whose elements square to 1 is a 2-group. Conversely, if g normalizes a
nontrivial 2-subgroup P, let E be the set of central elements of P whose square is 1. It is a
subgroup, it is nontrivial because the center of the nontrivial finite 2-group P is a nontrivial
2-group and so contains an element of order 2 (Cauchy), and conjugation by g preserves it because
it preserves P.
-/

theorem OMA.solution : type_of% @OMA.S_mo_260270.main := by
  intro G _ _ g
  constructor
  · rintro ⟨P, hP, hP2, hg⟩
    have hg1 := Subgroup.mem_normalizer_iff.mp hg
    have hg2 := Subgroup.mem_normalizer_iff''.mp hg
    obtain ⟨w, hwP, hwc, hw2, hw1⟩ :
        ∃ w : G, w ∈ P ∧ (∀ y ∈ P, Commute w y) ∧ w ^ 2 = 1 ∧ w ≠ 1 := by
      have hnt : Nontrivial ↥P := (Subgroup.nontrivial_iff_ne_bot P).mpr hP
      have hcnt : Nontrivial ↥(Subgroup.center ↥P) := hP2.center_nontrivial
      have hcp : IsPGroup 2 ↥(Subgroup.center ↥P) := hP2.to_subgroup _
      obtain ⟨k, hk0, hk⟩ := hcp.nontrivial_iff_card.mp hcnt
      have hdvd : 2 ∣ Nat.card ↥(Subgroup.center ↥P) := by
        rw [hk]
        exact dvd_pow_self 2 hk0.ne'
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
      refine ⟨((z : ↥P) : G), (z : ↥P).2, fun y hy => ?_, ?_, ?_⟩
      · exact (congrArg Subtype.val (Subgroup.mem_center_iff.mp z.2 ⟨y, hy⟩)).symm
      · have h1 : z ^ 2 = 1 := by
          rw [← hz]
          exact pow_orderOf_eq_one z
        have h2 : ((z ^ 2 : ↥(Subgroup.center ↥P)) : ↥P) = 1 := congrArg Subtype.val h1
        exact congrArg Subtype.val h2
      · intro h
        have hz1 : z = 1 := Subtype.ext (Subtype.ext h)
        rw [hz1, orderOf_one] at hz
        exact absurd hz (by decide)
    obtain ⟨E, hE⟩ : ∃ E : Subgroup G,
        ∀ x, x ∈ E ↔ (x ∈ P ∧ (∀ y ∈ P, Commute x y) ∧ x ^ 2 = 1) :=
      ⟨{ carrier := {x | x ∈ P ∧ (∀ y ∈ P, Commute x y) ∧ x ^ 2 = 1}
         mul_mem' := fun {a b} ha hb => ⟨P.mul_mem ha.1 hb.1,
           fun y hy => (ha.2.1 y hy).mul_left (hb.2.1 y hy),
           by rw [(ha.2.1 b hb.1).mul_pow, ha.2.2, hb.2.2, one_mul]⟩
         one_mem' := ⟨P.one_mem, fun y _ => Commute.one_left y, one_pow 2⟩
         inv_mem' := fun {a} ha => ⟨P.inv_mem ha.1, fun y hy => (ha.2.1 y hy).inv_left,
           by rw [inv_pow, ha.2.2, inv_one]⟩ },
        fun _ => Iff.rfl⟩
    refine ⟨E, ?_, ?_, ?_⟩
    · intro hbot
      have hwE : w ∈ E := (hE w).mpr ⟨hwP, hwc, hw2⟩
      rw [hbot, Subgroup.mem_bot] at hwE
      exact hw1 hwE
    · intro x hx
      exact ((hE x).mp hx).2.2
    · rw [Subgroup.mem_normalizer_iff]
      intro x
      constructor
      · intro hx
        obtain ⟨hxP, hxc, hx2⟩ := (hE x).mp hx
        refine (hE _).mpr ⟨(hg1 x).mp hxP, fun y hy => ?_, ?_⟩
        · have hc := (Commute.conj_iff g).mpr (hxc _ ((hg2 y).mp hy))
          have e : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
          rw [e] at hc
          exact hc
        · rw [conj_pow, hx2, mul_one, mul_inv_cancel]
      · intro hx
        obtain ⟨hxP, hxc, hx2⟩ := (hE _).mp hx
        refine (hE x).mpr ⟨(hg1 x).mpr hxP, fun y hy => ?_, ?_⟩
        · exact (Commute.conj_iff g).mp (hxc _ ((hg1 y).mp hy))
        · rw [conj_pow] at hx2
          have e : x ^ 2 = g⁻¹ * (g * x ^ 2 * g⁻¹) * g := by group
          rw [e, hx2, mul_one, inv_mul_cancel]
  · rintro ⟨E, hE, hE2, hg⟩
    refine ⟨E, hE, fun x => ⟨1, ?_⟩, hg⟩
    rw [pow_one]
    exact Subtype.ext (hE2 x x.2)
