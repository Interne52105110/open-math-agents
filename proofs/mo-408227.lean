import OMAStatements.S_mo_408227
import Mathlib

/-!
An absorbing set B is the union of the sets of two-sided multiples of its elements, and a
union of such sets is absorbing by associativity. Absorption passes to the additive closure
by induction (distributivity), and then the span over a field equals the additive closure,
since scalar multiplication is left multiplication by an element of the algebra. In ℚ × ℚ the
set of pairs with a zero coordinate is absorbing, spans everything, and misses (1, 1).
-/

theorem OMA.solution : type_of% @OMA.S_mo_408227.main := by
  have hL : ∀ (R : Type) [Ring R] (B : Set R), (∀ r b : R, b ∈ B → r * b ∈ B ∧ b * r ∈ B) →
      ∀ r x : R, x ∈ AddSubgroup.closure B →
        r * x ∈ AddSubgroup.closure B ∧ x * r ∈ AddSubgroup.closure B := by
    intro R _ B H r x hx
    refine AddSubgroup.closure_induction
      (p := fun y _ => r * y ∈ AddSubgroup.closure B ∧ y * r ∈ AddSubgroup.closure B)
      (fun y hy => ⟨AddSubgroup.subset_closure (H r y hy).1,
        AddSubgroup.subset_closure (H r y hy).2⟩)
      ⟨by rw [mul_zero]; exact zero_mem _, by rw [zero_mul]; exact zero_mem _⟩
      (fun _ _ _ _ h1 h2 => ⟨by rw [mul_add]; exact add_mem h1.1 h2.1,
        by rw [add_mul]; exact add_mem h1.2 h2.2⟩)
      (fun _ _ h => ⟨by rw [mul_neg]; exact neg_mem h.1, by rw [neg_mul]; exact neg_mem h.2⟩)
      hx
  refine ⟨fun R _ B => ⟨⟨fun H => ⟨B, ?_⟩, ?_⟩, hL R B⟩, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      refine Set.mem_iUnion₂.2 ⟨x, hx, ?_⟩
      exact (⟨1, 1, by rw [one_mul, mul_one]⟩ : ∃ r s : R, x = r * x * s)
    · intro hx
      obtain ⟨b, hb, hm⟩ := Set.mem_iUnion₂.1 hx
      have hm' : ∃ r s : R, x = r * b * s := hm
      obtain ⟨r, s, rfl⟩ := hm'
      exact (H s (r * b) (H r b hb).1).2
  · rintro ⟨C, rfl⟩ r x hx
    obtain ⟨c, hc, hm⟩ := Set.mem_iUnion₂.1 hx
    have hm' : ∃ r s : R, x = r * c * s := hm
    obtain ⟨r', s, rfl⟩ := hm'
    refine ⟨Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩, Set.mem_iUnion₂.2 ⟨c, hc, ?_⟩⟩
    · exact (⟨r * r', s, by simp only [mul_assoc]⟩ : ∃ a b : R, r * (r' * c * s) = a * c * b)
    · exact (⟨r', s * r, by simp only [mul_assoc]⟩ : ∃ a b : R, r' * c * s * r = a * c * b)
  · intro K R _ _ _ B H
    apply Set.Subset.antisymm
    · intro x hx
      rw [SetLike.mem_coe] at hx ⊢
      exact Submodule.span_induction (p := fun y _ => y ∈ AddSubgroup.closure B)
        (fun y hy => AddSubgroup.subset_closure hy) (zero_mem _)
        (fun _ _ _ _ h1 h2 => add_mem h1 h2)
        (fun k y _ hy => by rw [Algebra.smul_def]; exact (hL R B H (algebraMap K R k) y hy).1)
        hx
    · intro x hx
      rw [SetLike.mem_coe] at hx ⊢
      exact AddSubgroup.closure_induction (p := fun y _ => y ∈ Submodule.span K B)
        (fun y hy => Submodule.subset_span hy) (zero_mem _)
        (fun _ _ _ _ h1 h2 => add_mem h1 h2) (fun _ _ h => neg_mem h) hx
  · refine ⟨{p | p.1 = 0 ∨ p.2 = 0}, ?_, ?_, ?_⟩
    · intro r b hb
      have hb' : b.1 = 0 ∨ b.2 = 0 := hb
      refine ⟨?_, ?_⟩ <;> show _ ∨ _ <;> simp only [Prod.fst_mul, Prod.snd_mul] <;>
        rcases hb' with h | h <;> simp [h]
    · rw [Submodule.eq_top_iff']
      intro p
      have hp : p = p.1 • ((1 : ℚ), (0 : ℚ)) + p.2 • ((0 : ℚ), (1 : ℚ)) := by
        ext <;> simp
      rw [hp]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr rfl)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
    · intro h
      have h11 : ((1 : ℚ), (1 : ℚ)) ∈ {p : ℚ × ℚ | p.1 = 0 ∨ p.2 = 0} := by
        rw [h]; exact Set.mem_univ _
      rcases h11 with h1 | h1 <;> simp at h1
