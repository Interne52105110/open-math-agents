import OMAStatements.S_mo_380203
import Mathlib

/-!
Write `W t = word f v t`. The `h i` act on `W t` by the scalar `wt i t`. Commuting `e i` past the
letters of `W q` yields the `contract` recursion (L3, proved for any additive homogeneous outer map
and any coefficient function `k` matching a permutation condition). An induction on the list of
raising letters then gives `word e (W q) r.reverse = coeff r q • v` whenever `r` is a permutation
of `q`, and the statement follows with `r = p.reverse`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_380203.main := by
  intro I K V _ _ _ _ A lam e f h v he hh hef hhf p q hpq
  have L0 : ∀ (g : I → V →ₗ[K] V) (l : List I) (i : I) (x : V),
      OMA.S_mo_380203.word g x (l ++ [i]) = OMA.S_mo_380203.word g (g i x) l := by
    intro g l i x
    induction l with
    | nil => rfl
    | cons j t ih =>
      show g j (OMA.S_mo_380203.word g x (t ++ [i])) = g j (OMA.S_mo_380203.word g (g i x) t)
      rw [ih]
  have L1 : ∀ (i : I) (t : List I), h i (OMA.S_mo_380203.word f v t)
      = OMA.S_mo_380203.wt A lam i t • OMA.S_mo_380203.word f v t := by
    intro i t
    induction t with
    | nil => exact hh i
    | cons j t ih =>
      show h i (f j (OMA.S_mo_380203.word f v t))
        = (OMA.S_mo_380203.wt A lam i t - A i j) • f j (OMA.S_mo_380203.word f v t)
      rw [hhf, ih, map_smul, sub_smul]
  have L2a : ∀ (l : List I) (x y : V), OMA.S_mo_380203.word e (x + y) l
      = OMA.S_mo_380203.word e x l + OMA.S_mo_380203.word e y l := by
    intro l x y
    induction l with
    | nil => rfl
    | cons j t ih =>
      show e j (OMA.S_mo_380203.word e (x + y) t)
        = e j (OMA.S_mo_380203.word e x t) + e j (OMA.S_mo_380203.word e y t)
      rw [ih, map_add]
  have L2b : ∀ (l : List I) (c : K) (x : V), OMA.S_mo_380203.word e (c • x) l
      = c • OMA.S_mo_380203.word e x l := by
    intro l c x
    induction l with
    | nil => rfl
    | cons j t ih =>
      show e j (OMA.S_mo_380203.word e (c • x) t) = c • e j (OMA.S_mo_380203.word e x t)
      rw [ih, map_smul]
  have L3 : ∀ (i : I) (q : List I) (φ : V → V), (∀ x y, φ (x + y) = φ x + φ y) →
      (∀ (c : K) x, φ (c • x) = c • φ x) → ∀ (k : List I → K),
      (∀ t : List I, List.Perm (i :: t) q → φ (OMA.S_mo_380203.word f v t) = k t • v) →
      φ (e i (OMA.S_mo_380203.word f v q)) = OMA.S_mo_380203.contract A lam i k q • v := by
    intro i q
    induction q with
    | nil =>
      intro φ _ hs k _
      have h0 : φ 0 = 0 := by
        have := hs 0 0
        rwa [zero_smul, zero_smul] at this
      show φ (e i v) = (0 : K) • v
      rw [he, h0, zero_smul]
    | cons j t ih =>
      intro φ ha hs k hk
      have h0 : φ 0 = 0 := by
        have := hs 0 0
        rwa [zero_smul, zero_smul] at this
      show φ (e i (f j (OMA.S_mo_380203.word f v t)))
        = (OMA.S_mo_380203.contract A lam i (fun s => k (j :: s)) t
          + (if i = j then OMA.S_mo_380203.wt A lam i t * k t else 0)) • v
      rw [hef, ha, add_smul]
      have h1 : φ (f j (e i (OMA.S_mo_380203.word f v t)))
          = OMA.S_mo_380203.contract A lam i (fun s => k (j :: s)) t • v := by
        apply ih (fun x => φ (f j x))
        · intro x y
          show φ (f j (x + y)) = φ (f j x) + φ (f j y)
          rw [map_add, ha]
        · intro c x
          show φ (f j (c • x)) = c • φ (f j x)
          rw [map_smul, hs]
        · intro s hsc
          show φ (f j (OMA.S_mo_380203.word f v s)) = k (j :: s) • v
          exact hk (j :: s) ((List.Perm.swap j i s).trans (List.Perm.cons j hsc))
      have h2 : φ (if i = j then h i (OMA.S_mo_380203.word f v t) else 0)
          = (if i = j then OMA.S_mo_380203.wt A lam i t * k t else 0) • v := by
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, if_pos rfl, L1, hs, hk t (List.Perm.refl _), smul_smul]
        · rw [if_neg hij, if_neg hij, h0, zero_smul]
      rw [h1, h2]
  have L4 : ∀ (r q : List I), List.Perm r q →
      OMA.S_mo_380203.word e (OMA.S_mo_380203.word f v q) r.reverse
        = OMA.S_mo_380203.coeff A lam r q • v := by
    intro r
    induction r with
    | nil =>
      intro q hq
      rw [List.nil_perm.mp hq]
      show v = (1 : K) • v
      exact (one_smul K v).symm
    | cons i r ih =>
      intro q hq
      rw [List.reverse_cons, L0]
      exact L3 i q (fun x => OMA.S_mo_380203.word e x r.reverse) (fun x y => L2a _ x y)
        (fun c x => L2b _ c x) (OMA.S_mo_380203.coeff A lam r)
        (fun t ht => ih t (hq.trans ht.symm).cons_inv)
  have := L4 p.reverse q ((List.reverse_perm p).trans (List.perm_iff_count.mpr hpq))
  rw [List.reverse_reverse] at this
  exact this
