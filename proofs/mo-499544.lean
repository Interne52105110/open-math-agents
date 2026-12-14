import OMAStatements.S_mo_499544
import Mathlib

/-!
Use completeness and separation to reconstruct a morphism from
compatible torsion morphisms. Successive lifts give surjectivity,
and shifting a sequence with zero first term identifies the kernel.
-/

open OMA.S_mo_499544 in
theorem OMA.solution : type_of% @OMA.S_mo_499544.main := by
  classical
  intro p _ k _ _ _ r _ M L V G _ _ _ _ _ _ _ _ _ F _ A D P gA gD hA hD hG hExact
  have liftSeq (z : ℕ → Hom F D) (hk : ∀ n, p ^ (n + 1) • z n = 0)
      (ht : ∀ n, p • z (n+1) = z n) :
      ∃ f : Hom F A, ∀ n x, (P.j n).val (f.val x) = (z n).val x := by
    have hex (x : M) : ∃ a : L, ∀ n, (P.j n).val a = (z n).val x := by
      apply P.complete (fun n => (z n).val x)
      · intro n
        exact (map_nsmul (homEval x) (p^(n+1)) (z n)).symm.trans
          ((congrArg (homEval x) (hk n)).trans (map_zero _))
      · intro n
        exact (map_nsmul (homEval x) p (z (n+1))).symm.trans (congrArg (homEval x) (ht n))
    choose a ha using hex
    let l : M →ₗ[WittVector p k] L :=
      { toFun := a
        map_add' := by
          intro x y
          apply P.separated
          funext n
          simp only [map_add, ha]
        map_smul' := by
          intro c x
          apply P.separated
          funext n
          simp only [RingHom.id_apply, map_smul, ha] }
    have hl (x : M) (n : ℕ) : (P.j n).val (l x) = (z n).val x := ha x n
    refine ⟨⟨l, ?_⟩, fun n x => hl x n⟩
    intro i x
    have hm : l x ∈ A.fil i := by
      apply P.fil_reflect
      intro n
      rw [hl]
      exact ((z n).property i x).choose
    refine ⟨hm, P.separated ?_⟩
    funext n
    obtain ⟨hu, he⟩ := (P.j n).property i ⟨l x, hm⟩
    obtain ⟨hv, hv'⟩ := (z n).property i x
    change (P.j n).val (A.phi i ⟨l x, hm⟩) = (P.j n).val (l (F.phi i x))
    rw [hl (F.phi i x) n, ← he, ← hv']
    exact congrArg (D.phi i) (Subtype.ext (hl x n))
  have onto : Function.Surjective (compare (F := F) P) := by
    intro t
    let B (n : ℕ) := {u : Hom F D // p ^ (n+1) • u = 0}
    have step (n : ℕ) (u : B n) : ∃ v : B (n+1), p • v.val = u.val := by
      obtain ⟨v, hv⟩ := hExact n u.val u.property
      refine ⟨⟨v, ?_⟩, hv⟩
      rw [pow_succ, mul_smul, hv]
      exact u.property
    choose nextU hn using step
    let start : B 0 := ⟨t.val, by rw [pow_one]; exact t.property⟩
    let u : ∀ n, B n := Nat.rec start nextU
    obtain ⟨f, hf⟩ := liftSeq (fun n => (u n).val) (fun n => (u n).property)
      (fun n => hn n (u n))
    exact ⟨f, Subtype.ext (Subtype.ext (LinearMap.ext (hf 0)))⟩
  have ker : (timesNat p (Hom F A)).range = (compare (F := F) P).ker := by
    ext f
    constructor
    · rintro ⟨u, rfl⟩
      change compare P (p • u) = 0
      rw [map_nsmul]
      apply Subtype.ext
      change p • (compare P u).val = 0
      exact (compare P u).property
    · intro hf
      have h0 : postcompose (P.j 0) f = 0 :=
        congrArg Subtype.val (show compare P f = 0 from hf)
      let z (n : ℕ) : Hom F D := postcompose (P.j n) f
      have tr (n : ℕ) : p • z (n+1) = z n := by
        apply Subtype.ext
        apply LinearMap.ext
        intro x
        change homEval x (p • z (n+1)) = homEval x (z n)
        rw [map_nsmul]
        exact P.transition n (f.val x)
      have kill (n : ℕ) : p ^ (n+1) • z (n+1) = 0 := by
        induction n with
        | zero => rw [pow_one, tr]; exact h0
        | succ n ih => rw [pow_succ, mul_smul, tr]; exact ih
      obtain ⟨u, hu⟩ := liftSeq (fun n => z (n+1)) kill (fun n => tr (n+1))
      refine ⟨u, Subtype.ext (LinearMap.ext ?_)⟩
      intro x
      change homEval x (p • u) = f.val x
      rw [map_nsmul]
      apply P.separated
      funext n
      change (P.j n).val (p • u.val x) = (P.j n).val (f.val x)
      rw [map_nsmul, hu]
      exact P.transition n (f.val x)
  let e := (QuotientAddGroup.quotientAddEquivOfEq ker).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (compare P) onto)
  refine ⟨e, fun _ => rfl, ?_⟩
  intro g f
  apply Subtype.ext
  apply Subtype.ext
  apply LinearMap.ext
  exact fun x => hG 0 g (f.val x)
