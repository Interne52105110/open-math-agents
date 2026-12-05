import OMAStatements.S_mo_307035
import Mathlib

/-!
Orbits of a flow partition the space, so two prime orbits sharing a point are equal. Hence the
passage count of `c` at `x` is `c p` for the prime orbit `p` through `x` (and `0` if there is none).
The unique cycle takes on each prime orbit the (constant) value of `w` there; it has finite support
by the covering hypothesis.
-/

theorem OMA.solution : type_of% @OMA.S_mo_307035.main := by
  classical
  intro X M φ π h0 hadd w hw hcov
  have hA : ∀ x y, y ∈ Set.range (fun t => φ t x) →
      Set.range (fun t => φ t y) = Set.range (fun t => φ t x) := by
    intro x y hy
    obtain ⟨t, rfl⟩ := hy
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      exact Set.mem_range.mpr ⟨s + t, hadd s t x⟩
    · rintro ⟨s, rfl⟩
      exact Set.mem_range.mpr
        ⟨s - t, show φ (s - t) (φ t x) = φ s x by rw [← hadd, sub_add_cancel]⟩
  have key : ∀ p : OMA.S_mo_307035.PrimeOrbit φ π, ∀ x, x ∈ p.val →
      p.val = Set.range (fun t => φ t x) := by
    intro p x hx
    obtain ⟨⟨x₁, hx₁, -, -⟩, -⟩ := p.property
    rw [hx₁] at hx ⊢
    exact (hA x₁ x hx).symm
  have hB : ∀ p q : OMA.S_mo_307035.PrimeOrbit φ π, ∀ x, x ∈ p.val → x ∈ q.val → p = q :=
    fun p q x hp hq => Subtype.ext ((key p x hp).trans (key q x hq).symm)
  have hwc : ∀ p : OMA.S_mo_307035.PrimeOrbit φ π, ∀ y, y ∈ p.val → ∀ y', y' ∈ p.val →
      w y = w y' := by
    intro p y hy y' hy'
    rw [key p y hy] at hy'
    obtain ⟨t, rfl⟩ := hy'
    exact (hw t y).symm
  have hC1 : ∀ (c : OMA.S_mo_307035.PrimeOrbit φ π →₀ ℕ) p x, x ∈ p.val →
      OMA.S_mo_307035.passage c x = c p := by
    intro c p x hxp
    unfold OMA.S_mo_307035.passage
    rw [Finsupp.sum, Finset.sum_eq_single p]
    · exact if_pos hxp
    · intro q _ hqp
      exact if_neg (fun hx => hqp (hB q p x hx hxp))
    · intro hp
      rw [Finsupp.notMem_support_iff.mp hp]
      exact ite_self 0
  have hC0 : ∀ (c : OMA.S_mo_307035.PrimeOrbit φ π →₀ ℕ) x,
      (∀ p : OMA.S_mo_307035.PrimeOrbit φ π, x ∉ p.val) →
      OMA.S_mo_307035.passage c x = 0 := by
    intro c x h
    unfold OMA.S_mo_307035.passage
    exact Finset.sum_eq_zero fun q _ => if_neg (h q)
  obtain ⟨S, hS⟩ := hcov
  have hne : ∀ p : OMA.S_mo_307035.PrimeOrbit φ π, ∃ y, y ∈ p.val := by
    intro p
    obtain ⟨⟨x₁, hx₁, -, -⟩, -⟩ := p.property
    refine ⟨x₁, ?_⟩
    rw [hx₁]
    exact Set.mem_range.mpr ⟨0, h0 x₁⟩
  choose rep hrep using hne
  refine ⟨Finsupp.onFinset S (fun p => w (rep p)) (fun p hp => ?_), fun x => ?_,
    fun c' hc' => Finsupp.ext fun p => ?_⟩
  · obtain ⟨p', hp'S, hp'⟩ := hS (rep p) hp
    rw [hB p p' (rep p) (hrep p) hp']
    exact hp'S
  · by_cases hx : ∃ p : OMA.S_mo_307035.PrimeOrbit φ π, x ∈ p.val
    · obtain ⟨p, hp⟩ := hx
      rw [hC1 _ p x hp, Finsupp.onFinset_apply]
      exact hwc p (rep p) (hrep p) x hp
    · rw [hC0 _ x (fun p hp => hx ⟨p, hp⟩)]
      by_contra hw0
      obtain ⟨p, -, hp⟩ := hS x (Ne.symm hw0)
      exact hx ⟨p, hp⟩
  · rw [Finsupp.onFinset_apply, ← hc' (rep p), hC1 c' p (rep p) (hrep p)]
