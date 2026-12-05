import OMAStatements.S_mo_260131
import Mathlib

/-!
Take L (a, b) = [[a, 2b], [b, a]], with determinant a^2 - 2 b^2, which vanishes only at 0 since
2 is not a square in ℚ. The Pell solutions (3a + 4b, 2a + 3b) starting at (1, 0) give infinitely
many distinct lattice points of determinant 1, so the terms equal 1 infinitely often and the
series is never summable.
-/

theorem OMA.solution : type_of% @OMA.S_mo_260131.main := by
  let f : ℤ × ℤ → Matrix (Fin 2) (Fin 2) ℚ :=
    fun p => !![(p.1 : ℚ), 2 * (p.2 : ℚ); (p.2 : ℚ), (p.1 : ℚ)]
  have hadd : ∀ p q : ℤ × ℤ, f (p + q) = f p + f q := by
    intro p q
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f]
    ring
  have hsmul : ∀ (c : ℤ) (p : ℤ × ℤ), f (c • p) = (RingHom.id ℤ) c • f p := by
    intro c p
    ext i j
    fin_cases i <;> fin_cases j <;> simp [f]
    ring
  let L : (ℤ × ℤ) →ₗ[ℤ] OMA.S_mo_260131.Mat := ⟨⟨f, hadd⟩, hsmul⟩
  have hLf : ∀ p, L p = f p := fun _ => rfl
  have hdet : ∀ p, (f p).det = (p.1 : ℚ) ^ 2 - 2 * (p.2 : ℚ) ^ 2 := by
    intro p
    simp only [f]
    rw [Matrix.det_fin_two_of]
    ring
  have hinj : Function.Injective L := by
    intro p q h
    have h1 := congrFun (congrFun h 0) 0
    have h2 := congrFun (congrFun h 1) 0
    rw [hLf, hLf] at h1 h2
    simp [f] at h1 h2
    exact Prod.ext h1 h2
  have hsq : ¬ IsSquare (2 : ℚ) :=
    (irrational_sqrt_ratCast_iff_of_nonneg (by norm_num)).mp
      (by rw [Rat.cast_ofNat]; exact irrational_sqrt_two)
  refine ⟨L, hinj, ?_, ?_⟩
  · rintro A ⟨p, rfl⟩ hA hd
    rw [hLf, hdet] at hd
    have hb : (p.2 : ℚ) = 0 := by
      by_contra hb
      apply hsq
      refine ⟨(p.1 : ℚ) / p.2, ?_⟩
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hb hb)]
      linear_combination -hd
    have ha : (p.1 : ℚ) = 0 := by
      rw [hb] at hd
      nlinarith
    have hp : p = 0 := Prod.ext (by exact_mod_cast ha) (by exact_mod_cast hb)
    exact hA (by rw [hp, map_zero])
  · intro s hs
    let P : ℕ → ℤ × ℤ := fun n =>
      Nat.rec ((1 : ℤ), (0 : ℤ)) (fun _ q => (3 * q.1 + 4 * q.2, 2 * q.1 + 3 * q.2)) n
    have hP : ∀ n, (P n).1 ^ 2 - 2 * (P n).2 ^ 2 = 1 ∧ 1 ≤ (P n).1 ∧ 0 ≤ (P n).2 := by
      intro n
      induction n with
      | zero =>
        show (1 : ℤ) ^ 2 - 2 * (0 : ℤ) ^ 2 = 1 ∧ (1 : ℤ) ≤ 1 ∧ (0 : ℤ) ≤ 0
        norm_num
      | succ n ih =>
        obtain ⟨h1, h2, h3⟩ := ih
        show (3 * (P n).1 + 4 * (P n).2) ^ 2 - 2 * (2 * (P n).1 + 3 * (P n).2) ^ 2 = 1 ∧
          1 ≤ 3 * (P n).1 + 4 * (P n).2 ∧ 0 ≤ 2 * (P n).1 + 3 * (P n).2
        exact ⟨by linear_combination h1, by linarith, by linarith⟩
    have hmono : StrictMono (fun n => (P n).1) := by
      apply strictMono_nat_of_lt_succ
      intro n
      obtain ⟨_, h2, h3⟩ := hP n
      show (P n).1 < 3 * (P n).1 + 4 * (P n).2
      linarith
    have hd1 : ∀ n, (L (P n)).det = 1 := by
      intro n
      rw [hLf, hdet]
      exact_mod_cast (hP n).1
    have hne : ∀ n, L (P n) ≠ 0 := by
      intro n h
      have := hd1 n
      rw [h, Matrix.det_zero] at this
      exact zero_ne_one this
    let ι : ℕ → {A : OMA.S_mo_260131.Mat // A ∈ LinearMap.range L ∧ A ≠ 0} :=
      fun n => ⟨L (P n), LinearMap.mem_range_self L (P n), hne n⟩
    have hι : Function.Injective ι := by
      intro m n h
      have h' : L (P m) = L (P n) := congrArg Subtype.val h
      have h'' := hinj h'
      exact hmono.injective (congrArg Prod.fst h'')
    have h2 := (hs.comp_injective hι).tendsto_atTop_zero
    have hc : (fun A : {A : OMA.S_mo_260131.Mat // A ∈ LinearMap.range L ∧ A ≠ 0} =>
        ((|A.val.det| : ℚ) : ℂ) ^ (-s)) ∘ ι = fun _ => (1 : ℂ) := by
      funext n
      show ((|(L (P n)).det| : ℚ) : ℂ) ^ (-s) = 1
      rw [hd1]
      simp
    rw [hc] at h2
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)
