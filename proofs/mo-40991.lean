import OMAStatements.S_mo_40991
import Mathlib

/-!
Coordinate shears and translations realize the same free generators as commutators
for every pair of distinct indices. Choose finite quotients separating all nontrivial
words in fixed lifts of those generators. Two shears agree in every chosen quotient
by Cantor's theorem, so correcting the fixed lifts by their commutators embeds a free
group into the kernel. Three disjoint initial-letter sets then contradict invariance.
-/

open OMA.S_mo_40991 in
theorem OMA.solution : type_of% @OMA.S_mo_40991.main := by
  classical
  let F := FreeGroup (Fin 3)
  have obstruction (K : Type) [Group K] (μK : IsAmenable K)
      (f : F →* K) (hf : Function.Injective f) : False := by
    obtain ⟨μ, pos, total, add, inv⟩ := μK
    let q : K → Quotient (QuotientGroup.rightRel f.range) :=
      Quotient.mk (QuotientGroup.rightRel f.range)
    have rep (x : K) : ∃ w, f w = x * (q x).out⁻¹ := by
      change x * (q x).out⁻¹ ∈ f.range
      apply QuotientGroup.rightRel_apply.mp
      exact Quotient.exact (Quotient.out_eq (q x))
    choose r hr using rep
    have act (a : F) (x : K) : r (f a * x) = a * r x := by
      have he : q x = q (f a * x) := by
        apply Quotient.sound
        apply QuotientGroup.rightRel_apply.mpr
        exact ⟨a, by rw [mul_inv_cancel_right]⟩
      apply hf
      rw [hr, map_mul, hr, he, mul_assoc]
    let S (i : Fin 3) : Set K := {x | (r x).toWord.head?.map Prod.fst = some i}
    have mono {s t : Set K} (h : s ⊆ t) : μ s ≤ μ t := by
      have e := add s (t \ s) Set.disjoint_sdiff_right
      rw [Set.union_sdiff_cancel h] at e
      rw [e]
      exact le_add_of_nonneg_right (pos _)
    have big (i : Fin 3) : 1 ≤ 2 * μ (S i) := by
      have sub : (fun x => f (FreeGroup.of i) * x) '' (S i)ᶜ ⊆ S i := by
        rintro _ ⟨x, hx, rfl⟩
        change ¬ (r x).toWord.head?.map Prod.fst = some i at hx
        change (r _).toWord.head?.map Prod.fst = some i
        rw [act, FreeGroup.toWord_mul, FreeGroup.toWord_of, List.singleton_append,
          FreeGroup.reduce.cons, FreeGroup.reduce_toWord]
        cases h : (r x).toWord with
        | nil => rfl
        | cons a l =>
          have hn : i ≠ a.1 := by simpa [h, ne_comm] using hx
          simp [hn]
      have m := mono sub
      rw [inv] at m
      have e := add (S i) (S i)ᶜ disjoint_compl_right
      rw [Set.union_compl_self, total] at e
      linarith
    have dis (i j : Fin 3) (h : i ≠ j) : Disjoint (S i) (S j) := by
      apply Set.disjoint_left.mpr
      intro x hi hj
      exact h (Option.some.inj (Eq.trans (Eq.symm hi) hj))
    have m := mono (Set.subset_univ (S 0 ∪ S 1 ∪ S 2))
    rw [total, add (S 0 ∪ S 1) (S 2) (disjoint_sup_left.mpr
      ⟨dis 0 2 (by decide), dis 1 2 (by decide)⟩), add _ _ (dis 0 1 (by decide))] at m
    linarith [big 0, big 1, big 2]
  let W := {w : F // w ≠ 1}
  let I := Set (W → ℕ)
  let X := (I → F) × F
  let G := Equiv.Perm X
  let shear (u : (I → F) → F) : G :=
    { toFun := fun p => (p.1, u p.1 * p.2)
      invFun := fun p => (p.1, (u p.1)⁻¹ * p.2)
      left_inv := fun p => Prod.ext rfl (inv_mul_cancel_left _ _)
      right_inv := fun p => Prod.ext rfl (mul_inv_cancel_left _ _) }
  let A (i : I) := shear (fun x => x i)
  let C : F →* G :=
    { toFun := fun w => shear (fun _ => w)
      map_one' := by
        apply Equiv.ext
        intro p
        exact Prod.ext rfl (one_mul p.2)
      map_mul' := by
        intro a b
        apply Equiv.ext
        intro p
        exact Prod.ext rfl (mul_assoc a b p.2) }
  have ci : Function.Injective C := by
    intro a b e
    have t : a * (1 : F) = b * 1 := congrArg (fun g : G => (g (1, 1)).2) e
    exact mul_right_cancel t
  have relation (i j : I) (h : i ≠ j) (w : F) :
      ∃ b : G, (A j * (A i)⁻¹) * b = C w * (b * (A j * (A i)⁻¹)) := by
    let u : I → F := fun k => if k = j then w else 1
    let b : G :=
      { toFun := fun p => (u * p.1, p.2)
        invFun := fun p => (u⁻¹ * p.1, p.2)
        left_inv := fun p => Prod.ext (inv_mul_cancel_left _ _) rfl
        right_inv := fun p => Prod.ext (mul_inv_cancel_left _ _) rfl }
    refine ⟨b, Equiv.ext fun p => Prod.ext rfl ?_⟩
    change (u j * p.1 j) * ((u i * p.1 i)⁻¹ * p.2) = w * (p.1 j * ((p.1 i)⁻¹ * p.2))
    simp [u, h, mul_assoc]
  refine ⟨G, inferInstance, ?_⟩
  rintro ⟨H, inst, N, normN, rf, am, ⟨e⟩⟩
  let π : H →* G := e.toMonoidHom.comp (QuotientGroup.mk' N)
  have sur : Function.Surjective π := e.surjective.comp (QuotientGroup.mk'_surjective N)
  choose s hs using sur
  let c : F →* H := FreeGroup.lift (fun k => s (C (FreeGroup.of k)))
  have pc (w : F) : π (c w) = C w := by
    exact FreeGroup.lift_unique (f := fun k => C (FreeGroup.of k)) (π.comp c)
      (fun k => by simp [c, hs]) |>.trans
      (FreeGroup.lift_unique C (fun _ => rfl)).symm
  have sep (w : W) : ∃ d : H → ℕ, ∀ a b : H, d a = d b →
      ∃ (L : Subgroup H) (_ : L.Normal), c w.val ∉ L ∧
        QuotientGroup.mk' L a = QuotientGroup.mk' L b := by
    have ne : c w.val ≠ 1 := by
      intro he
      apply w.property
      apply ci
      rw [← pc, he, map_one, map_one]
    obtain ⟨L, nl, fin, out⟩ := rf _ ne
    obtain ⟨enc, inj⟩ := Countable.exists_injective_nat (H ⧸ L)
    exact ⟨fun x => enc (QuotientGroup.mk' L x), fun _ _ he => ⟨L, nl, out, inj he⟩⟩
  choose d hd using sep
  let code : I → W → ℕ := fun i w => d w (s (A i))
  have collision : ¬ Function.Injective code := by
    intro hi
    let t : I := {x | x ∉ Function.invFun code x}
    have ht : code t ∈ t ↔ code t ∉ t := by
      change code t ∉ Function.invFun code (code t) ↔ _
      rw [Function.leftInverse_invFun hi t]
    exact iff_not_self ht
  unfold Function.Injective at collision
  push Not at collision
  obtain ⟨i, j, eq, ne⟩ := collision
  let a := s (A j) * (s (A i))⁻¹
  have corr (k : Fin 3) : ∃ z : N, ∀ (L : Subgroup H) [L.Normal],
      QuotientGroup.mk' L a = 1 →
      QuotientGroup.mk' L z.val = QuotientGroup.mk' L (c (FreeGroup.of k)) := by
    obtain ⟨b, hb⟩ := relation i j ne (FreeGroup.of k)
    let y := (a * s b) * (s b * a)⁻¹
    have py : π y = C (FreeGroup.of k) := by
      simp only [y, a, map_mul, map_inv, hs, hb, mul_inv_cancel_right]
    have mem : y⁻¹ * c (FreeGroup.of k) ∈ N := by
      apply (QuotientGroup.eq_one_iff _).mp
      apply e.injective
      rw [map_one]
      change π (y⁻¹ * c (FreeGroup.of k)) = 1
      rw [map_mul, map_inv, py, pc, inv_mul_cancel]
    refine ⟨⟨_, mem⟩, ?_⟩
    intro L nl ha
    change QuotientGroup.mk' L (y⁻¹ * c (FreeGroup.of k)) = _
    simp only [y, map_mul, map_inv, ha, one_mul, mul_one, mul_inv_cancel, inv_one]
  choose z hz using corr
  let f : F →* N := FreeGroup.lift z
  apply obstruction N am f
  apply (injective_iff_map_eq_one f).mpr
  intro w hw
  by_contra hn
  obtain ⟨L, nl, out, same⟩ := hd ⟨w, hn⟩ (s (A i)) (s (A j)) (congrFun eq ⟨w, hn⟩)
  let q := QuotientGroup.mk' L
  have ha : q a = 1 := by
    unfold a q
    rw [map_mul, map_inv, same, mul_inv_cancel]
  have agree : (q.comp N.subtype).comp f = q.comp c := by
    apply FreeGroup.lift.symm.injective
    funext k
    change q (f (FreeGroup.of k)).val = q (c (FreeGroup.of k))
    rw [show f (FreeGroup.of k) = z k from FreeGroup.lift_apply_of (f := z)]
    exact hz k L ha
  have he : q (f w).val = q (c w) := DFunLike.congr_fun agree w
  apply out
  apply (QuotientGroup.eq_one_iff _).mp
  change q (c w) = 1
  rw [← he, hw, Subgroup.coe_one, map_one]
