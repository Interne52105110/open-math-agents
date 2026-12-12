import OMAStatements.S_mo_424850
import Mathlib

/-!
Finite root-system computations for `E_6`.
* Concrete Gram matrices and pairings are checked by `decide`.
* Positive definiteness: `6 ⟨v, v⟩` is an explicit sum of six squares.
* Reflections are involutive isometries by bilinearity and `⟨α_k, α_k⟩ = 2`.
* The word `w0 = [2,3,1,4,5,3,2,4,3,1]` sends `α₁` to `θ`.
* The two `A_5 × A_1` lattices are `{v | 2 ∣ v 1} = {v | 2 ∣ ⟨v, θ⟩}` and
  `{v | 2 ∣ v 2} = {v | 2 ∣ ⟨v, α₁⟩}`; the isometry `w0⁻¹` (which sends `θ` to `α₁`)
  exchanges them.
-/

open OMA.S_mo_424850 in
theorem OMA.solution : type_of% @OMA.S_mo_424850.main := by
  have hsymm : ∀ u v : Fin 6 → ℤ, e6Pair u v = e6Pair v u := by
    intro u v
    simp only [e6Pair]
    ring
  have hlin : ∀ (u w z : Fin 6 → ℤ) (a : ℤ),
      e6Pair (fun i => u i - a * w i) z = e6Pair u z - a * e6Pair w z := by
    intro u w z a
    simp only [e6Pair]
    ring
  have hbil : ∀ (u v w z : Fin 6 → ℤ) (a b : ℤ),
      e6Pair (fun i => u i - a * w i) (fun i => v i - b * z i) =
        e6Pair u v - b * e6Pair u z - a * e6Pair w v + a * b * e6Pair w z := by
    intro u v w z a b
    simp only [e6Pair]
    ring
  have hself : ∀ k : Fin 6, e6Pair (simpleRoot k) (simpleRoot k) = 2 := by decide
  have hreflpair : ∀ (k : Fin 6) (u v : Fin 6 → ℤ),
      e6Pair (e6Refl k u) (e6Refl k v) = e6Pair u v := by
    intro k u v
    have h := hbil u v (simpleRoot k) (simpleRoot k) (e6Pair u (simpleRoot k))
      (e6Pair v (simpleRoot k))
    rw [hself, hsymm (simpleRoot k) v] at h
    show e6Pair (fun i => u i - e6Pair u (simpleRoot k) * simpleRoot k i)
      (fun i => v i - e6Pair v (simpleRoot k) * simpleRoot k i) = e6Pair u v
    rw [h]
    ring
  have hinv : ∀ (k : Fin 6) (u : Fin 6 → ℤ), e6Refl k (e6Refl k u) = u := by
    intro k u
    have h1 : e6Pair (e6Refl k u) (simpleRoot k) = -e6Pair u (simpleRoot k) := by
      have h := hlin u (simpleRoot k) (simpleRoot k) (e6Pair u (simpleRoot k))
      rw [hself] at h
      show e6Pair (fun i => u i - e6Pair u (simpleRoot k) * simpleRoot k i) (simpleRoot k) = _
      rw [h]
      ring
    funext i
    show e6Refl k u i - e6Pair (e6Refl k u) (simpleRoot k) * simpleRoot k i = u i
    rw [h1]
    show u i - e6Pair u (simpleRoot k) * simpleRoot k i -
      -e6Pair u (simpleRoot k) * simpleRoot k i = u i
    ring
  have happ_pair : ∀ (l : List (Fin 6)) (u v : Fin 6 → ℤ),
      e6Pair (applyWeylWord l u) (applyWeylWord l v) = e6Pair u v := by
    intro l
    induction l with
    | nil => intro u v; rfl
    | cons k ks ih =>
      intro u v
      simp only [applyWeylWord]
      rw [ih]
      exact hreflpair k u v
  have happend : ∀ (l₁ l₂ : List (Fin 6)) (v : Fin 6 → ℤ),
      applyWeylWord (l₁ ++ l₂) v = applyWeylWord l₂ (applyWeylWord l₁ v) := by
    intro l₁
    induction l₁ with
    | nil => intro l₂ v; rfl
    | cons k ks ih =>
      intro l₂ v
      simp only [List.cons_append, applyWeylWord]
      exact ih l₂ (e6Refl k v)
  have hrev : ∀ (l : List (Fin 6)) (v : Fin 6 → ℤ),
      applyWeylWord l.reverse (applyWeylWord l v) = v := by
    intro l
    induction l with
    | nil => intro v; rfl
    | cons k ks ih =>
      intro v
      rw [List.reverse_cons, happend]
      simp only [applyWeylWord]
      rw [ih]
      exact hinv k v
  have c1 : e6Refl 2 (simpleRoot 0) = ![1, 0, 1, 0, 0, 0] := by decide
  have c2 : e6Refl 3 ![1, 0, 1, 0, 0, 0] = ![1, 0, 1, 1, 0, 0] := by decide
  have c3 : e6Refl 1 ![1, 0, 1, 1, 0, 0] = ![1, 1, 1, 1, 0, 0] := by decide
  have c4 : e6Refl 4 ![1, 1, 1, 1, 0, 0] = ![1, 1, 1, 1, 1, 0] := by decide
  have c5 : e6Refl 5 ![1, 1, 1, 1, 1, 0] = ![1, 1, 1, 1, 1, 1] := by decide
  have c6 : e6Refl 3 ![1, 1, 1, 1, 1, 1] = ![1, 1, 1, 2, 1, 1] := by decide
  have c7 : e6Refl 2 ![1, 1, 1, 2, 1, 1] = ![1, 1, 2, 2, 1, 1] := by decide
  have c8 : e6Refl 4 ![1, 1, 2, 2, 1, 1] = ![1, 1, 2, 2, 2, 1] := by decide
  have c9 : e6Refl 3 ![1, 1, 2, 2, 2, 1] = ![1, 1, 2, 3, 2, 1] := by decide
  have c10 : e6Refl 1 ![1, 1, 2, 3, 2, 1] = e6HighestRoot := by decide
  have hw0 : applyWeylWord ([2, 3, 1, 4, 5, 3, 2, 4, 3, 1] : List (Fin 6)) (simpleRoot 0) =
      e6HighestRoot := by
    simp only [applyWeylWord]
    rw [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10]
  have hθ0 : applyWeylWord ([2, 3, 1, 4, 5, 3, 2, 4, 3, 1] : List (Fin 6)).reverse
      e6HighestRoot = simpleRoot 0 := by
    rw [← hw0]
    exact hrev _ _
  have hp0 : ∀ y : Fin 6 → ℤ, e6Pair y (simpleRoot 0) = 2 * y 0 - y 2 := by
    intro y
    show 2 * (y 0 * 1 + y 1 * 0 + y 2 * 0 + y 3 * 0 + y 4 * 0 + y 5 * 0) -
      (y 0 * 0 + y 2 * 1 + y 1 * 0 + y 3 * 0 + y 2 * 0 + y 3 * 0 + y 3 * 0 + y 4 * 0 +
        y 4 * 0 + y 5 * 0) = 2 * y 0 - y 2
    ring
  have hpθ : ∀ y : Fin 6 → ℤ, e6Pair y e6HighestRoot = y 1 := by
    intro y
    show 2 * (y 0 * 1 + y 1 * 2 + y 2 * 2 + y 3 * 3 + y 4 * 2 + y 5 * 1) -
      (y 0 * 2 + y 2 * 1 + y 1 * 3 + y 3 * 2 + y 2 * 3 + y 3 * 2 + y 3 * 2 + y 4 * 3 +
        y 4 * 1 + y 5 * 2) = y 1
    ring
  have hspan2 : ∀ v : Fin 6 → ℤ, 2 ∣ v 1 → inIntSpan6 basisA5xA1Del2 v := by
    rintro v ⟨m, hm⟩
    refine ⟨![v 0 - m, v 2 - 2 * m, v 3 - 3 * m, v 4 - 2 * m, v 5 - m, -m], ?_⟩
    funext i
    fin_cases i <;> simp [intComb6, basisA5xA1Del2, simpleRoot, e6Alpha0, e6HighestRoot] <;> omega
  have hspan3 : ∀ v : Fin 6 → ℤ, 2 ∣ v 2 → inIntSpan6 basisA5xA1Del3 v := by
    rintro v ⟨m, hm⟩
    refine ⟨![-m, v 1 - 2 * m, v 3 - 3 * m, v 4 - 2 * m, v 5 - m, v 0 - m], ?_⟩
    funext i
    fin_cases i <;> simp [intComb6, basisA5xA1Del3, simpleRoot, e6Alpha0, e6HighestRoot] <;> omega
  have hD2 : ∀ i : Fin 6, 2 ∣ basisA5xA1Del2 i 1 := by decide
  have hD3 : ∀ i : Fin 6, 2 ∣ basisA5xA1Del3 i 2 := by decide
  refine ⟨⟨hsymm, by decide, ?_, fun k u v => ⟨hinv k u, hreflpair k u v⟩, by decide,
    ⟨_, hw0⟩, by decide⟩, ⟨by decide, ?_, ?_, by decide, ?_, ?_⟩,
    ⟨by decide, ([2, 3, 1, 4, 5, 3, 2, 4, 3, 1] : List (Fin 6)).reverse,
      fun u v => happ_pair _ u v, ?_, ?_⟩, by decide, by decide, by decide⟩
  · rintro v ⟨i, hi⟩
    by_contra hc
    rw [not_lt] at hc
    simp only [e6Pair] at hc
    have s1 : (2 * v 0 - v 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * v 0 - v 2), sq_nonneg (3 * v 2 - 2 * v 3),
        sq_nonneg (2 * v 5 - v 4), sq_nonneg (3 * v 4 - 2 * v 3), sq_nonneg (2 * v 1 - v 3),
        sq_nonneg (v 3)]
    have s2 : (3 * v 2 - 2 * v 3) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * v 0 - v 2), sq_nonneg (3 * v 2 - 2 * v 3),
        sq_nonneg (2 * v 5 - v 4), sq_nonneg (3 * v 4 - 2 * v 3), sq_nonneg (2 * v 1 - v 3),
        sq_nonneg (v 3)]
    have s3 : (2 * v 5 - v 4) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * v 0 - v 2), sq_nonneg (3 * v 2 - 2 * v 3),
        sq_nonneg (2 * v 5 - v 4), sq_nonneg (3 * v 4 - 2 * v 3), sq_nonneg (2 * v 1 - v 3),
        sq_nonneg (v 3)]
    have s4 : (3 * v 4 - 2 * v 3) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * v 0 - v 2), sq_nonneg (3 * v 2 - 2 * v 3),
        sq_nonneg (2 * v 5 - v 4), sq_nonneg (3 * v 4 - 2 * v 3), sq_nonneg (2 * v 1 - v 3),
        sq_nonneg (v 3)]
    have s5 : (2 * v 1 - v 3) ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * v 0 - v 2), sq_nonneg (3 * v 2 - 2 * v 3),
        sq_nonneg (2 * v 5 - v 4), sq_nonneg (3 * v 4 - 2 * v 3), sq_nonneg (2 * v 1 - v 3),
        sq_nonneg (v 3)]
    have s6 : v 3 ^ 2 = 0 := by
      nlinarith [sq_nonneg (2 * v 0 - v 2), sq_nonneg (3 * v 2 - 2 * v 3),
        sq_nonneg (2 * v 5 - v 4), sq_nonneg (3 * v 4 - 2 * v 3), sq_nonneg (2 * v 1 - v 3),
        sq_nonneg (v 3)]
    have l1 := (pow_eq_zero_iff two_ne_zero).mp s1
    have l2 := (pow_eq_zero_iff two_ne_zero).mp s2
    have l3 := (pow_eq_zero_iff two_ne_zero).mp s3
    have l4 := (pow_eq_zero_iff two_ne_zero).mp s4
    have l5 := (pow_eq_zero_iff two_ne_zero).mp s5
    have l6 := (pow_eq_zero_iff two_ne_zero).mp s6
    have z0 : v 0 = 0 := by omega
    have z1 : v 1 = 0 := by omega
    have z2 : v 2 = 0 := by omega
    have z3 : v 3 = 0 := by omega
    have z4 : v 4 = 0 := by omega
    have z5 : v 5 = 0 := by omega
    have hz : ∀ k : Fin 6, v k = 0 := by
      intro k
      fin_cases k <;> assumption
    exact hi (hz i)
  · rintro v ⟨c, rfl⟩
    show (3 : ℤ) ∣ c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 0 + c 5 * -3
    omega
  · rintro ⟨c, hc⟩
    have h := congrFun hc 3
    change c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 0 + c 5 * -3 = 1 at h
    omega
  · rintro v ⟨c, rfl⟩
    show (2 : ℤ) ∣ c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 0 + c 5 * -2
    omega
  · rintro ⟨c, hc⟩
    have h := congrFun hc 1
    change c 0 * 0 + c 1 * 0 + c 2 * 0 + c 3 * 0 + c 4 * 0 + c 5 * -2 = 1 at h
    omega
  · intro i
    apply hspan3
    have e1 : e6Pair (applyWeylWord ([2, 3, 1, 4, 5, 3, 2, 4, 3, 1] : List (Fin 6)).reverse
        (basisA5xA1Del2 i)) (simpleRoot 0) = e6Pair (basisA5xA1Del2 i) e6HighestRoot := by
      rw [← hθ0]
      exact happ_pair _ _ _
    rw [hp0, hpθ] at e1
    have := hD2 i
    omega
  · intro i
    apply hspan2
    rw [List.reverse_reverse]
    have e1 : e6Pair (applyWeylWord ([2, 3, 1, 4, 5, 3, 2, 4, 3, 1] : List (Fin 6))
        (basisA5xA1Del3 i)) e6HighestRoot = e6Pair (basisA5xA1Del3 i) (simpleRoot 0) := by
      rw [← hw0]
      exact happ_pair _ _ _
    rw [hp0, hpθ] at e1
    have := hD3 i
    omega
