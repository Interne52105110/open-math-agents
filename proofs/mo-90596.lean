import OMAStatements.S_mo_90596
import Mathlib

/-!
Any completion b is forced: the margin with two inner indices gives b(i, j, *) = u(i, j), then the
margin with one inner index and the symmetry give b(i, *, *) = v(i), and the last margin gives
b(*, *, *) = w; all other entries follow by symmetry. This proves uniqueness, and shows that the
symmetry of the margins and of a and the bit conditions on a, u, v, w are necessary. Conversely,
under these conditions the forced array is symmetric (u is symmetric because the margins and a
are), has bit entries, and has the prescribed margins by the definitions of u, v, w.
-/

open OMA.S_mo_90596 in
def mo_90596_B {I : Type} [Fintype I] (Ω : Option I → Option I → ℤ) (a : Arr I) :
    Option I → Option I → Option I → ℤ
  | some i, some j, some k => a i j k
  | some i, some j, none => u Ω a i j
  | some i, none, some k => u Ω a i k
  | none, some j, some k => u Ω a j k
  | some i, none, none => v Ω a i
  | none, some j, none => v Ω a j
  | none, none, some k => v Ω a k
  | none, none, none => w Ω a

open OMA.S_mo_90596 in
private lemma mo_90596_uniq {I : Type} [Fintype I] (Ω : Option I → Option I → ℤ) (a : Arr I)
    (b : Arr (Option I)) (hb : Extends Ω a b) : b = mo_90596_B Ω a := by
  obtain ⟨⟨⟨s1, s2⟩, _, hsum⟩, hext⟩ := hb
  have F1 : ∀ i j, b (some i) (some j) none = u Ω a i j := by
    intro i j
    have h := hsum (some i) (some j)
    rw [Fintype.sum_option] at h
    simp only [hext] at h
    show b (some i) (some j) none = Ω (some i) (some j) - ∑ k, a i j k
    linarith
  have F2 : ∀ i, b (some i) none none = v Ω a i := by
    intro i
    have h := hsum (some i) none
    rw [Fintype.sum_option] at h
    have e : ∀ k, b (some i) none (some k) = u Ω a i k := fun k => (s2 _ _ _).trans (F1 i k)
    simp only [e] at h
    show b (some i) none none = Ω (some i) none - ∑ k, u Ω a i k
    linarith
  have e3 : ∀ k, b none none (some k) = v Ω a k := fun k =>
    (s2 none none (some k)).trans ((s1 none (some k) none).trans (F2 k))
  have F3 : b none none none = w Ω a := by
    have h := hsum none none
    rw [Fintype.sum_option] at h
    simp only [e3] at h
    show b none none none = Ω none none - ∑ k, v Ω a k
    linarith
  funext i j k
  cases i <;> cases j <;> cases k
  · exact F3
  · exact e3 _
  · exact (s1 _ _ _).trans (F2 _)
  · exact (s1 _ _ _).trans ((s2 _ _ _).trans (F1 _ _))
  · exact F2 _
  · exact (s2 _ _ _).trans (F1 _ _)
  · exact F1 _ _
  · exact hext _ _ _

open OMA.S_mo_90596 in
private lemma mo_90596_ext {I : Type} [Fintype I] (Ω : Option I → Option I → ℤ) (a : Arr I)
    (h : (∀ i j, Ω i j = Ω j i) ∧ Sym a ∧ (∀ i j k, Bit (a i j k)) ∧
      (∀ i j, Bit (u Ω a i j)) ∧ (∀ i, Bit (v Ω a i)) ∧ Bit (w Ω a)) :
    Extends Ω a (mo_90596_B Ω a) := by
  obtain ⟨hΩ, ⟨a1, a2⟩, hbit, hu, hv, hw⟩ := h
  have usym : ∀ i j, u Ω a i j = u Ω a j i := by
    intro i j
    have hs : ∑ k, a i j k = ∑ k, a j i k := Finset.sum_congr rfl (fun k _ => a1 i j k)
    have h := hΩ (some i) (some j)
    show Ω (some i) (some j) - ∑ k, a i j k = Ω (some j) (some i) - ∑ k, a j i k
    linarith
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun _ _ _ => rfl⟩
  · intro i j k
    cases i <;> cases j <;> cases k
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact usym _ _
    · exact a1 _ _ _
  · intro i j k
    cases i <;> cases j <;> cases k
    · rfl
    · rfl
    · rfl
    · exact usym _ _
    · rfl
    · rfl
    · rfl
    · exact a2 _ _ _
  · intro i j k
    cases i <;> cases j <;> cases k
    · exact hw
    · exact hv _
    · exact hv _
    · exact hu _ _
    · exact hv _
    · exact hu _ _
    · exact hu _ _
    · exact hbit _ _ _
  · intro i j
    rw [Fintype.sum_option]
    rcases i with _ | i <;> rcases j with _ | j
    · show Ω none none - ∑ k, v Ω a k + ∑ k, v Ω a k = Ω none none
      ring
    · show Ω (some j) none - ∑ k, u Ω a j k + ∑ k, u Ω a j k = Ω none (some j)
      rw [hΩ none (some j)]
      ring
    · show Ω (some i) none - ∑ k, u Ω a i k + ∑ k, u Ω a i k = Ω (some i) none
      ring
    · show Ω (some i) (some j) - ∑ k, a i j k + ∑ k, a i j k = Ω (some i) (some j)
      ring

open OMA.S_mo_90596 in
theorem OMA.solution : type_of% @OMA.S_mo_90596.main := by
  intro I _ Ω a
  refine ⟨⟨fun h => ⟨mo_90596_B Ω a, mo_90596_ext Ω a h⟩, ?_⟩, fun b c hb hc =>
    (mo_90596_uniq Ω a b hb).trans (mo_90596_uniq Ω a c hc).symm⟩
  rintro ⟨b, hb⟩
  have hbB := mo_90596_uniq Ω a b hb
  subst hbB
  obtain ⟨⟨⟨s1, s2⟩, hbit, hsum⟩, _⟩ := hb
  refine ⟨fun i j => ?_, ⟨fun i j k => s1 (some i) (some j) (some k),
    fun i j k => s2 (some i) (some j) (some k)⟩,
    fun i j k => hbit (some i) (some j) (some k), fun i j => hbit (some i) (some j) none,
    fun i => hbit (some i) none none, hbit none none none⟩
  rw [← hsum i j, ← hsum j i]
  exact Finset.sum_congr rfl (fun k _ => s1 i j k)
