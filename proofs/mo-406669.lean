import OMAStatements.S_mo_406669
import Mathlib

/-!
Use the identity and a diagonal matrix with three distinct entries.
Each singular member kills exactly one coordinate axis.
-/

open OMA.S_mo_406669 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_406669.main) := by
  classical
  intro H
  let d : Fin 3 → ℂ := fun i => i.val
  have hd : Function.Injective d := by
    intro i j h
    apply Fin.ext
    exact_mod_cast (show (i.val : ℂ) = j.val from h)
  let A : Conic := 1
  let B : Conic := Matrix.diagonal d
  let e : Fin 3 → Fin 3 → ℂ := fun i => Pi.single i 1
  have he (i : Fin 3) : e i ≠ 0 := by
    intro h
    simpa [e] using congrFun h i
  have act (p : Fin 2 → ℂ) (x : Fin 3 → ℂ) (i : Fin 3) :
      (member A B p).mulVec x i = (p 0 + p 1 * d i) * x i := by
    simp [member, A, B, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.mulVec_diagonal]
    ring
  have uniq (p : Fin 2 → ℂ) (hp : p ≠ 0) (i j : Fin 3)
      (hi : p 0 + p 1 * d i = 0) (hj : p 0 + p 1 * d j = 0) : i = j := by
    have h : p 1 * (d i - d j) = 0 := by linear_combination hi - hj
    rcases mul_eq_zero.mp h with h | h
    · simp [h] at hi
      exact (hp (by ext k; fin_cases k <;> simp [hi, h])).elim
    exact hd (sub_eq_zero.mp h)
  have root (p : Fin 2 → ℂ) (x : Fin 3 → ℂ) (hx : x ≠ 0)
      (h : (member A B p).mulVec x = 0) : ∃ i, p 0 + p 1 * d i = 0 := by
    by_contra! hn
    apply hx
    ext i
    exact (mul_eq_zero.mp ((act p x i).symm.trans (congrFun h i))).resolve_left (hn i)
  have ker (p : Fin 2 → ℂ) (hp : p ≠ 0) (i : Fin 3) (hi : p 0 + p 1 * d i = 0)
      (x : Fin 3 → ℂ) : (member A B p).mulVec x = 0 ↔ ∃ c : ℂ, x = c • e i := by
    constructor
    · intro h
      refine ⟨x i, ?_⟩
      ext j
      by_cases hj : j = i
      · simp [hj, e]
      have hz := (mul_eq_zero.mp ((act p x j).symm.trans (congrFun h j))).resolve_left
        (fun h' => hj (uniq p hp j i h' hi))
      simp [e, hj, hz]
    · rintro ⟨c, rfl⟩
      ext j
      rw [act]
      by_cases hj : j = i <;> simp [e, hj, hi]
  let v : Fin 3 → Fin 2 → ℂ := fun i => ![-d i, 1]
  have hv (i) : v i ≠ 0 := by
    intro h
    simpa [v] using congrFun h 1
  let q := fun i => Projectivization.mk ℂ (v i) (hv i)
  have inj : Function.Injective q := by
    intro i j h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
    have h1 := congrFun ha 1
    simp [v] at h1
    apply hd
    simpa [v, h1, eq_comm] using congrFun ha 0
  have hs : singularParameters A B = Set.range q := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl, x, hx, h⟩
      obtain ⟨i, hi⟩ := root p x hx h
      refine ⟨i, (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨p 1, ?_⟩ |>.symm⟩
      ext k
      fin_cases k <;> simp [v]
      linear_combination -hi
    · rintro ⟨i, rfl⟩
      exact ⟨v i, hv i, rfl, e i, he i, (ker _ (hv i) i (by simp [v]) _).mpr ⟨1, by simp⟩⟩
  have hl : IsLefschetz A B := by
    refine ⟨Matrix.isSymm_one, Matrix.isSymm_diagonal _, ?_, ?_, ?_, hs ▸ Set.finite_range q⟩
    · intro p hp h
      have hh (i : Fin 3) : p 0 + p 1 * d i = 0 := by
        simpa [h, e] using (act p (e i) i).symm
      exact absurd (uniq p hp 0 1 (hh 0) (hh 1)) (by decide)
    · intro x hx ha _ p hp h
      obtain ⟨i, hi⟩ := root p x hx h
      obtain ⟨c, rfl⟩ := (ker p hp i hi x).mp h
      simp [A, e, dotProduct, Pi.single_apply] at ha
      exact hx (by simp [ha])
    · rintro p hp ⟨x, hx, h⟩
      obtain ⟨i, hi⟩ := root p x hx h
      exact ⟨e i, he i, ker p hp i hi⟩
  have hh := H A B hl
  rw [hs, Set.ncard_range_of_injective inj, Nat.card_fin] at hh
  exact (by decide : ¬ Even 3) hh
