import OMAStatements.S_mo_309604
import Mathlib

/-!
Divide the integral coboundary by the modulus before reducing modulo two.
Linearity and the square-zero relation control changes of lift. The finite
pairings are tested with coordinate vectors.
-/

open OMA.S_mo_309604 in
theorem OMA.solution : type_of% @OMA.S_mo_309604.main := by
  refine ⟨?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n r bd hc
    let m : Int := ↑(2 ^ n : Nat)
    have pos : 0 < m := by unfold m; positivity
    have sum (s : Nat) (f : Fin s → Int) : sumFinInt f = ∑ i, f i := by
      induction s with
      | zero => simp [sumFinInt]
      | succ s ih =>
        rw [sumFinInt, ih, Fin.sum_univ_castSucc]
        rfl
    have sq (k : Nat) (f : Fin (r k) → Int) (j : Fin (r (k+2))) :
        cobd bd (k+1) (cobd bd k f) j = 0 := by
      simp only [cobd, sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro i _
      have h := hc k i j
      rw [sum] at h
      calc
        _ = (∑ t, bd k i t * bd (k+1) t j) * f i := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intros
          ring
        _ = 0 := by rw [h, zero_mul]
    have lin (k : Nat) (f g : Fin (r k) → Int) (a : Int) (j : Fin (r (k+1))) :
        cobd bd k (fun i => f i + a * g i) j = cobd bd k f j + a * cobd bd k g j := by
      simp only [cobd, sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intros
      ring
    have div (x : Int) (hx : x % m = 0) : m * (x / m) = x := by
      have e := Int.emod_add_mul_ediv x m
      rw [hx, zero_add] at e
      exact e
    have shift (k : Nat) (f g : Fin (r k) → Int) (hf : IsCocycleMod m bd k f)
        (hg : ∀ i, (g i - f i) % m = 0) :
        CohomEqMod 2 bd k (bockstein n bd k g) (bockstein n bd k f) := by
      let q := fun i => (g i - f i) / m
      have e : g = fun i => f i + m * q i := by
        funext i
        unfold q
        rw [div _ (hg i)]
        ring
      refine ⟨q, ?_⟩
      intro j
      have d : cobd bd k g j / m = cobd bd k f j / m + cobd bd k q j := by
        apply mul_left_cancel₀ pos.ne'
        rw [mul_add, div _ (hf j)]
        have t : cobd bd k g j = cobd bd k f j + m * cobd bd k q j :=
          (congrArg (fun p => cobd bd k p j) e).trans (lin k f q m j)
        rw [t]
        apply div
        rw [Int.add_emod, hf j, Int.mul_emod_right]
        simp
      change (cobd bd k g j / m % 2 - cobd bd k f j / m % 2 - cobd bd k q j) % 2 = 0
      rw [d]
      omega
    refine ⟨?_, shift, ?_, ?_⟩
    · intro k f hf j
      let q := fun i => cobd bd k f i / m
      have e : cobd bd k f = fun i => (0 : Int) + m * q i := by
        funext i
        rw [zero_add]
        exact (div _ (hf i)).symm
      have z := sq k f j
      rw [e, lin] at z
      have zz : cobd bd (k+1) (fun _ => 0) j = 0 := by simp [cobd, sum]
      rw [zz, zero_add] at z
      have h := (mul_eq_zero.mp z).resolve_left pos.ne'
      have t : bockstein n bd k f = fun i => q i + (-2) * (q i / 2) := by
        funext i
        change q i % 2 = _
        omega
      rw [t, lin, h]
      omega
    · rintro k f ⟨g, hg⟩
      have hz : IsCocycleMod m bd (k+1) (cobd bd k g) := by
        intro j
        rw [sq, Int.zero_emod]
      obtain ⟨q, hq⟩ := shift _ _ f hz hg
      refine ⟨q, fun j => ?_⟩
      have e := hq j
      unfold bockstein at e
      simpa [sq, bockstein] using e
    · intro k f g hf hg j
      have d : cobd bd k (fun i => f i + g i) j / m =
          cobd bd k f j / m + cobd bd k g j / m := by
        have h := lin k f g 1 j
        simp only [one_mul] at h
        rw [h]
        apply mul_left_cancel₀ pos.ne'
        rw [mul_add, div _ (hf j), div _ (hg j)]
        apply div
        rw [Int.add_emod, hf j, hg j]
        simp
      unfold bockstein
      unfold m at d
      rw [d]
      omega
  ·
    intro k
    rcases k with _ | _ | _ | _ | _ | _ | k
    all_goals try decide
    intro i
    exact Fin.elim0 i
  ·
    intro k
    rcases k with _ | _ | _ | _ | _ | _ | k
    all_goals try decide
    intro i
    exact Fin.elim0 i
  · intro j
    rfl
  · rintro ⟨f, h⟩
    have e := h 0
    change (1 - (0 + 2 * f 0)) % 2 = 0 at e
    omega
  · rintro a ha ⟨f, h⟩
    have e := h 0
    change ((0 + 2 * a 0) / 2 % 2 - (0 + 2 * f 0)) % 2 = 0 at e
    omega
  · intro c h
    have e := congrFun h 0
    change 0 + 2 * c 0 = 0 at e
    omega
  ·
    intro k
    rcases k with _ | _ | _ | _ | _ | _ | k
    all_goals try decide
    intro i
    exact Fin.elim0 i
  · intro c
    funext i
    change 0 + 0 * c 0 = 0
    ring
  · intro k hk a ha
    obtain ⟨i, hi⟩ := ha
    interval_cases k
    · change Fin 1 at i
      fin_cases i
      · refine ⟨fun j => decide (j.val = 0), ?_⟩
        simpa [pdPairM, rM] using hi
    · change Fin 2 at i
      fin_cases i
      · refine ⟨fun j => decide (j.val = 0), ?_⟩
        simpa [pdPairM, rM] using hi
      · refine ⟨fun j => decide (j.val = 1), ?_⟩
        simpa [pdPairM, rM] using hi
    · change Fin 3 at i
      fin_cases i
      · refine ⟨fun j => decide (j.val = 0), ?_⟩
        simpa [pdPairM, rM] using hi
      · refine ⟨fun j => decide (j.val = 2), ?_⟩
        simpa [pdPairM, rM] using hi
      · refine ⟨fun j => decide (j.val = 1), ?_⟩
        simpa [pdPairM, rM] using hi
    · change Fin 3 at i
      fin_cases i
      · refine ⟨fun j => decide (j.val = 0), ?_⟩
        simpa [pdPairM, rM] using hi
      · refine ⟨fun j => decide (j.val = 2), ?_⟩
        simpa [pdPairM, rM] using hi
      · refine ⟨fun j => decide (j.val = 1), ?_⟩
        simpa [pdPairM, rM] using hi
    · change Fin 2 at i
      fin_cases i
      · refine ⟨fun j => decide (j.val = 0), ?_⟩
        simpa [pdPairM, rM] using hi
      · refine ⟨fun j => decide (j.val = 1), ?_⟩
        simpa [pdPairM, rM] using hi
    · change Fin 1 at i
      fin_cases i
      · refine ⟨fun j => decide (j.val = 0), ?_⟩
        simpa [pdPairM, rM] using hi
  · intro f _ j
    change (0 + 0 * f 0 + 0 * f 1) / 2 % 2 = 0
    omega
  · refine ⟨fun i => decide (i.val = 0), ⟨0, rfl⟩, ?_, ?_⟩
    · intro x
      simp [pdPairM, sq2Deg3M]
    · intro f h
      have a := h (fun i => decide (i.val = 0))
      have b := h (fun i => decide (i.val = 2))
      have c := h (fun i => decide (i.val = 1))
      simp [pdPairM, sq2Deg3M, rM] at a b c
      funext i
      change Fin 3 at i
      fin_cases i <;> simp [a, b, c]
  · unfold IsCocycleMod
    decide
  · rintro ⟨f, h⟩
    have e := h 1
    change (1 - (0 + 0 * f 0 + 4 * f 1)) % 2 = 0 at e
    omega
  ·
    intro k
    rcases k with _ | _ | _ | _ | _ | _ | k
    all_goals try decide
    intro i
    exact Fin.elim0 i
  ·
    intro k
    rcases k with _ | _ | _ | _ | _ | _ | k
    all_goals try decide
    intro i
    exact Fin.elim0 i
  · unfold IsCocycleInt
    decide
  · unfold IsCocycleMod
    decide
  · rintro ⟨f, h⟩
    have e := h 0
    change (1 - (0 + 0 * f 0)) % 2 = 0 at e
    omega
  · decide
  · intro j
    rfl
  · funext i
    exact Fin.elim0 i
  · decide
  · rfl
  · intro j
    exact Fin.elim0 j
