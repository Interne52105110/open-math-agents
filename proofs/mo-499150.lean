import OMAStatements.S_mo_499150
import Mathlib

/-!
(1) Filter the finite type of all binary operations.
(2) Min is an inverse semigroup whose natural order is the given order. Conversely, products of
idempotents are idempotent (idempotents commute), every element is a product of idempotents
(using totality of the natural order), so the semigroup is a commutative band whose natural
order is a ≤ b iff a·b = a, which forces a·b = min a b.
-/

theorem OMA.solution : type_of% @OMA.S_mo_499150.main := by
  refine ⟨?_, ?_⟩
  · intro P _ _ _ _
    classical
    refine ⟨Finset.univ.filter (fun m => OMA.S_mo_499150.orderedTable m),
      Finset.univ.filter (fun m => OMA.S_mo_499150.orderedTable m ∧ OMA.S_mo_499150.hasIdentity m),
      ?_, ?_⟩ <;> intro m <;> simp
  · intro P _ m
    constructor
    · rintro ⟨⟨hassoc, hinv, hcomm⟩, hord⟩
      have hprod : ∀ e f, m e e = e → m f f = f → m (m e f) (m e f) = m e f := by
        intro e f he hf
        rw [hassoc e f (m e f), ← hassoc f e f, hcomm f e hf he, hassoc e f f, hf,
          ← hassoc e e f, he]
      have hidem : ∀ a, m a a = a := by
        intro a
        obtain ⟨b, hab, hba⟩ := hinv a
        have hp : m (m a b) (m a b) = m a b := by rw [← hassoc, hab]
        have hq : m (m b a) (m b a) = m b a := by rw [← hassoc, hba]
        rcases le_total a (m a b) with h | h
        · obtain ⟨e, he, hea⟩ := (hord a (m a b)).mpr h
          rw [← hea]
          exact hprod e (m a b) he hp
        · obtain ⟨e, he, hea⟩ := (hord (m a b) a).mpr h
          have hb1 : b = m (m b e) a := by
            calc b = m (m b a) b := hba.symm
            _ = m b (m a b) := hassoc b a b
            _ = m b (m e a) := by rw [hea]
            _ = m (m b e) a := (hassoc b e a).symm
          have hcomm2 : m e (m a b) = m (m a b) e := hcomm e (m a b) he hp
          have hee : ∀ x, m e (m e x) = m e x := by
            intro x
            rw [← hassoc, he]
          have hc : m (m (m b e) a) (m (m b e) a) = m (m b e) a := by
            calc m (m (m b e) a) (m (m b e) a) = m b (m (m e (m a b)) (m e a)) := by
                  simp only [hassoc]
            _ = m b (m (m (m a b) e) (m e a)) := by rw [hcomm2]
            _ = m (m (m b a) b) (m e a) := by simp only [hassoc, hee]
            _ = m (m b e) a := by rw [hba, hassoc]
          have hb : m b b = b := by
            rw [← hb1] at hc
            exact hc
          have ha : a = m (m a b) (m b a) := by
            rw [← hassoc, hassoc a b b, hb, hab]
          rw [ha]
          exact hprod _ _ hp hq
      intro a b
      have hle : ∀ x y, x ≤ y → m x y = x := by
        intro x y hxy
        obtain ⟨e, _, hey⟩ := (hord x y).mpr hxy
        rw [← hey, hassoc, hidem]
      rcases le_total a b with h | h
      · rw [hle a b h, min_eq_left h]
      · rw [hcomm a b (hidem a) (hidem b), hle b a h, min_eq_right h]
    · intro hm
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · intro a b c
        simp only [hm, min_assoc]
      · intro a
        exact ⟨a, by rw [hm, hm, min_self, min_self], by rw [hm, hm, min_self, min_self]⟩
      · intro a b _ _
        rw [hm, hm, min_comm]
      · intro a b
        constructor
        · rintro ⟨e, _, he⟩
          rw [hm] at he
          rw [← he]
          exact min_le_right _ _
        · intro h
          exact ⟨a, by rw [hm, min_self], by rw [hm, min_eq_left h]⟩
