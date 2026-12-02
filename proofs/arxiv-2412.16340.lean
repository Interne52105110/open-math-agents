import OMAStatements.S_arxiv_2412_16340
import Mathlib

/-!
In both cases q := y * z (equal to x or to x ^ 2) is nonzero, multiplication by q is injective on every
graded piece and maps A n onto A (i + j + n). Then multiplication by y is injective (through z * y = q)
and surjective (z * v = q * u, and multiplication by z is injective on A (i + n) since y * z = q), so
y would be periodic of degree 0 < i < k, against minimality.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2412_16340.main := by
  intro R _ A _ k x hx hmin i j y z hi hik
  obtain ⟨hx0, hxb⟩ := hx
  have inj : ∀ n, ∀ u ∈ A n, (x : R) * u = 0 → u = 0 := by
    intro n u hu h
    have h2 : (⟨u, hu⟩ : A n) = 0 := (hxb n).1 (Subtype.ext (by simp [h]))
    simpa using congrArg Subtype.val h2
  have surj : ∀ n, ∀ v ∈ A (k + n), ∃ u ∈ A n, (x : R) * u = v := by
    intro n v hv
    obtain ⟨⟨u, hu⟩, h⟩ := (hxb n).2 ⟨v, hv⟩
    exact ⟨u, hu, congrArg Subtype.val h⟩
  have key : ∀ (q : R) (K : ℕ), K = i + j → (y : R) * z = q → q ≠ 0 →
      (∀ n, ∀ u ∈ A n, q * u = 0 → u = 0) →
      (∀ n, ∀ v ∈ A (K + n), ∃ u ∈ A n, q * u = v) → False := by
    intro q K hK hq hq0 injq surjq
    apply hmin i hi hik y
    unfold OMA.S_arxiv_2412_16340.Periodic
    refine ⟨?_, fun n => ⟨?_, ?_⟩⟩
    · intro hy
      apply hq0
      rw [← hq, hy, zero_mul]
    · intro u u' h
      have h' : (y : R) * u = y * u' := congrArg Subtype.val h
      apply Subtype.ext
      have hm : (u : R) - u' ∈ A n := sub_mem u.2 u'.2
      have := injq n _ hm (by
        rw [← hq, mul_comm (y : R) z, mul_assoc, mul_sub, h', sub_self, mul_zero])
      exact sub_eq_zero.1 this
    · rintro ⟨v, hv⟩
      have hzv : (z : R) * v ∈ A (K + n) := by
        have := SetLike.mul_mem_graded z.2 hv
        rwa [show j + (i + n) = K + n by omega] at this
      obtain ⟨u, hu, hqu⟩ := surjq n _ hzv
      refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
      show (y : R) * u = v
      have ht : v - (y : R) * u ∈ A (i + n) := sub_mem hv (SetLike.mul_mem_graded y.2 hu)
      have hzt : (z : R) * (v - y * u) = 0 := by
        rw [mul_sub, ← hqu, ← hq]
        ring
      have hqt : q * (v - y * u) = 0 := by
        rw [← hq, mul_assoc, hzt, mul_zero]
      exact (sub_eq_zero.1 (injq _ _ ht hqt)).symm
  rintro (⟨hK, hq⟩ | ⟨hK, hq⟩)
  · exact key x k hK.symm hq hx0 inj surj
  · apply key ((x : R) ^ 2) (k + k) hK.symm hq
    · intro h
      apply hx0
      apply inj k x x.2
      rw [← pow_two]
      exact h
    · intro n u hu h
      apply inj n u hu
      apply inj (k + n) _ (SetLike.mul_mem_graded x.2 hu)
      rw [← mul_assoc, ← pow_two]
      exact h
    · intro n v hv
      have hv' : v ∈ A (k + (k + n)) := by
        rwa [show k + (k + n) = k + k + n by omega]
      obtain ⟨u1, hu1, h1⟩ := surj (k + n) v hv'
      obtain ⟨u, hu, h2⟩ := surj n u1 hu1
      exact ⟨u, hu, by rw [pow_two, mul_assoc, h2, h1]⟩
