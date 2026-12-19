import OMAStatements.S_mo_117369
import Mathlib

/-!
Two elements of H agreeing on all differences a p - a q agree on J (these generate J), hence
are equal by faithfulness. In particular z * z = 1 and z is central. If i g = z, the Abel sums
a p + a (g p) are constant, so the pair hypothesis gives a function with a fibre of size two.
Conversely, for a degree-two function the fibre through p is {p, g p}, so a p + a (g p) is
constant by Abel, whence i g and z agree on differences and i g = z. The isomorphisms are
then i itself (hyperelliptic case) or (g, u) mapped to i g * (1 or z). Finally J is infinite
(a is injective) and t maps injectively to a group element translating by t.
-/

theorem OMA.solution : type_of% @OMA.S_mo_117369.main := by
  classical
  intro X G J H F S _ _ _ _ _ _ _ a i z deg value fiber ha hgen hi hsurj _ hzneg hequiv hcard
    hmem habel hpair hdeg2
  have agree : ∀ h₁ h₂ : H, (∀ p q, h₁ • (a p - a q) = h₂ • (a p - a q)) → h₁ = h₂ := by
    intro h₁ h₂ h
    apply FaithfulSMul.eq_of_smul_eq_smul (α := J)
    intro t
    have ht : t ∈ AddSubgroup.closure {t | ∃ p q, t = a p - a q} := by
      rw [hgen]; exact AddSubgroup.mem_top t
    induction ht using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨p, q, rfl⟩ : ∃ p q, x = a p - a q := hx
      exact h p q
    | zero => rw [smul_zero, smul_zero]
    | add x y _ _ hx hy => rw [smul_add, smul_add, hx, hy]
    | neg x _ hx => rw [smul_neg, smul_neg, hx]
  have hzz : z * z = 1 := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α := J)
    intro t
    rw [mul_smul, hzneg, hzneg, neg_neg, one_smul]
  have hzc : ∀ h : H, h * z = z * h := by
    intro h
    apply FaithfulSMul.eq_of_smul_eq_smul (α := J)
    intro t
    rw [mul_smul, mul_smul, hzneg, hzneg, smul_neg]
  have P1 : (∃ g, i g = z) ↔ ∃ f, deg f = 2 := by
    constructor
    · rintro ⟨g, hg⟩
      have hsum : ∀ p q, a (g • p) + a p = a (g • q) + a q := by
        intro p q
        have := hequiv g p q
        rw [hg, hzneg] at this
        calc a (g • p) + a p = (a (g • p) - a (g • q)) + a (g • q) + a p := by abel
          _ = -(a p - a q) + a (g • q) + a p := by rw [this]
          _ = a (g • q) + a q := by abel
      obtain ⟨p⟩ : Nonempty X := inferInstance
      obtain ⟨r, hr⟩ := Infinite.exists_notMem_finset ({p, g • p, g⁻¹ • p} : Finset X)
      have hpr : p ≠ r := by
        intro e; subst e; exact hr (by simp)
      have hpgr : p ≠ g • r := by
        intro e; subst e; exact hr (by simp)
      have hgpr : g • p ≠ r := by
        intro e; subst e; exact hr (by simp)
      have hgpgr : g • p ≠ g • r := fun e => hpr (MulAction.injective g e)
      have hs : a p + a (g • p) = a r + a (g • r) := by
        rw [add_comm (a p), add_comm (a r)]; exact hsum p r
      obtain ⟨f, u, _, hfu, _⟩ := hpair p (g • p) r (g • r) hpr hpgr hgpr hgpgr hs
      exact ⟨f, by rw [← hcard f u, hfu]; simp⟩
    · rintro ⟨f, hf⟩
      obtain ⟨g, hg⟩ := hdeg2 f hf
      have hsum : ∀ p, ((fiber f (value f p)).map a).sum = a p + a (g • p) := by
        intro p
        obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.mp ((hcard f (value f p)).trans hf)
        have hx : x = p ∨ x = g • p :=
          (hg p x).mp ((hmem f x _).mp (by rw [hxy]; simp))
        have hy : y = p ∨ y = g • p :=
          (hg p y).mp ((hmem f y _).mp (by rw [hxy]; simp))
        have hp := (hmem f p (value f p)).mpr rfl
        rw [hxy] at hp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hp
        have hgp := (hmem f (g • p) (value f p)).mpr ((hg p (g • p)).mpr (Or.inr rfl))
        rw [hxy] at hgp
        simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hgp
        rw [hxy]
        simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
          Multiset.sum_cons, Multiset.sum_singleton]
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · rw [hx, hy] at hgp
          rw [hx, hy, hgp.elim id id]
        · rw [hx, hy]
        · rw [hx, hy, add_comm]
        · rw [hx, hy] at hp
          have h' : p = g • p := hp.elim id id
          rw [hx, hy, ← h']
      have hc : ∀ p q, a p + a (g • p) = a q + a (g • q) := by
        intro p q
        rw [← hsum p, ← hsum q]
        exact habel f _ _
      refine ⟨g, agree _ _ fun p q => ?_⟩
      rw [hequiv, hzneg]
      have := hc p q
      calc a (g • p) - a (g • q) = (a p + a (g • p)) - a p - a (g • q) := by abel
        _ = (a q + a (g • q)) - a p - a (g • q) := by rw [this]
        _ = -(a p - a q) := by abel
  refine ⟨P1, ?_, ?_, ?_⟩
  · intro hf
    obtain ⟨g0, hg0⟩ := P1.mpr hf
    have surj : Function.Surjective i := by
      intro h
      obtain ⟨g, e | e⟩ := hsurj h
      · exact ⟨g, e.symm⟩
      · exact ⟨g * g0, by rw [map_mul, hg0, e]⟩
    exact ⟨MulEquiv.ofBijective i ⟨hi, surj⟩, fun _ => rfl⟩
  · intro hnf
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    obtain ⟨ψ, hψ1, hψm⟩ : ∃ ψ : ℤˣ →* H, ψ 1 = 1 ∧ ψ (-1) = z := by
      refine ⟨{ toFun := (fun u => (if u = 1 then 1 else z))
                map_one' := if_pos rfl
                map_mul' := ?_ },
        (show (if (1 : ℤˣ) = 1 then (1 : H) else z) = 1 from if_pos rfl),
        (show (if (-1 : ℤˣ) = 1 then (1 : H) else z) = z from if_neg hne)⟩
      intro u v
      rcases Int.units_eq_one_or u with rfl | rfl <;> rcases Int.units_eq_one_or v with rfl | rfl
      · simp
      · simp
      · simp
      · show (if (-1 : ℤˣ) * -1 = 1 then 1 else z) =
          (if (-1 : ℤˣ) = 1 then 1 else z) * (if (-1 : ℤˣ) = 1 then 1 else z)
        rw [Int.units_mul_self, if_pos rfl, if_neg hne, hzz]
    have hψ : ∀ u, ψ u = 1 ∨ ψ u = z := by
      intro u
      rcases Int.units_eq_one_or u with rfl | rfl
      · exact Or.inl hψ1
      · exact Or.inr hψm
    have hcomm : ∀ (u : ℤˣ) (h : H), ψ u * h = h * ψ u := by
      intro u h
      rcases hψ u with e | e
      · rw [e, one_mul, mul_one]
      · rw [e, hzc h]
    obtain ⟨φ, hφ⟩ : ∃ φ : G × ℤˣ →* H, ∀ g u, φ (g, u) = i g * ψ u := by
      refine ⟨{ toFun := fun x => i x.1 * ψ x.2, map_one' := ?_, map_mul' := ?_ },
        fun _ _ => rfl⟩
      · show i 1 * ψ 1 = 1
        rw [map_one, map_one, one_mul]
      · intro x y
        show i (x.1 * y.1) * ψ (x.2 * y.2) = i x.1 * ψ x.2 * (i y.1 * ψ y.2)
        rw [map_mul, map_mul]
        simp only [mul_assoc]
        rw [← mul_assoc (ψ x.2) (i y.1) (ψ y.2), hcomm x.2 (i y.1), mul_assoc]
    have inj : Function.Injective φ := by
      rw [injective_iff_map_eq_one]
      rintro ⟨g, u⟩ hx
      rw [hφ] at hx
      rcases Int.units_eq_one_or u with rfl | rfl
      · rw [hψ1, mul_one, ← map_one i] at hx
        exact Prod.ext (hi hx) rfl
      · rw [hψm] at hx
        exfalso
        apply hnf
        apply P1.mp
        refine ⟨g, ?_⟩
        rw [eq_inv_of_mul_eq_one_left hx, inv_eq_of_mul_eq_one_right hzz]
    have surj : Function.Surjective φ := by
      intro h
      obtain ⟨g, e | e⟩ := hsurj h
      · exact ⟨(g, 1), by rw [hφ, hψ1, mul_one, e]⟩
      · exact ⟨(g, -1), by rw [hφ, hψm, e]⟩
    exact ⟨MulEquiv.ofBijective φ ⟨inj, surj⟩, fun g => (hφ g 1).trans (by rw [hψ1, mul_one]),
      (hφ 1 (-1)).trans (by rw [map_one, hψm, one_mul])⟩
  · intro B _ _ hB
    have : Infinite J := Infinite.of_injective a ha
    refine Infinite.of_injective (fun t => Classical.choose (hB t)) ?_
    intro s t hst
    have hst' : Classical.choose (hB s) = Classical.choose (hB t) := hst
    have h1 := Classical.choose_spec (hB s) 0
    have h2 := Classical.choose_spec (hB t) 0
    rw [hst', h2, add_zero, add_zero] at h1
    exact h1.symm
