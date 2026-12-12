import OMAStatements.S_mo_303562
import Mathlib

/-!
Rename free set variables when merging prefixes. A number witness can be stored
as a singleton set and recovered uniquely below the whole set prefix.
-/

open OMA.S_mo_303562 in
theorem OMA.solution : type_of% @OMA.S_mo_303562.main := by
  classical
  intro M single
  let N := ℕ → ℕ
  let E := ℕ → Set ℕ
  let lift (f : N) := consEnv 0 (fun i => f i + 1)
  have shift (f : N) (e : E) (s : Set ℕ) :
      consEnv s e ∘ lift f = consEnv s (e ∘ f) := by
    funext i
    cases i <;> rfl
  have drop (f : N) (e : E) (s : Set ℕ) :
      consEnv s e ∘ (fun i => f i + 1) = e ∘ f := rfl
  have ren {p} (hp : IsArithmetical p) (f : N) :
      ∃ q, IsArithmetical q ∧ ∀ (r : N) (e : E), eval M q r e ↔ eval M p r (e ∘ f) := by
    induction hp with
    | eq t u => exact ⟨_, .eq t u, fun _ _ => Iff.rfl⟩
    | mem t i => exact ⟨_, .mem t (f i), fun _ _ => Iff.rfl⟩
    | neg _ ih =>
      obtain ⟨q,hq,h⟩ := ih
      exact ⟨_, .neg hq, fun r e => not_congr (h r e)⟩
    | and _ _ ih ig =>
      obtain ⟨q,hq,h⟩ := ih
      obtain ⟨u,hu,g⟩ := ig
      exact ⟨_, .and hq hu, fun r e => and_congr (h r e) (g r e)⟩
    | exNat _ ih =>
      obtain ⟨q,hq,h⟩ := ih
      exact ⟨_, .exNat hq, fun r e => exists_congr fun a => h (consEnv a r) e⟩
  have any (P : Set ℕ → Prop) (Q : Prop) :
      (∀ s ∈ M, P s ∧ Q) ↔ (∀ s ∈ M, P s) ∧ Q :=
    ⟨fun h => ⟨fun s hs => (h s hs).1, (h _ (single 0)).2⟩,
      fun h s hs => ⟨h.1 s hs, h.2⟩⟩
  have someSet (P : Set ℕ → Prop) (Q : Prop) :
      (∃ s ∈ M, P s ∧ Q) ↔ (∃ s ∈ M, P s) ∧ Q := by
    constructor
    · rintro ⟨s,hs,h,hq⟩
      exact ⟨⟨s,hs,h⟩,hq⟩
    · rintro ⟨⟨s,hs,h⟩,hq⟩
      exact ⟨s,hs,h,hq⟩
  have arith {p q} (hp : IsAnalytical p) (hq : IsArithmetical q) (f g : N) :
      ∃ u, IsAnalytical u ∧ ∀ (r : N) (e : E),
        eval M u r e ↔ eval M p r (e ∘ f) ∧ eval M q r (e ∘ g) := by
    induction hp generalizing f g with
    | arith h =>
      obtain ⟨a,ha,ea⟩ := ren h f
      obtain ⟨b,hb,eb⟩ := ren hq g
      exact ⟨_, .arith (.and ha hb), fun r e => and_congr (ea r e) (eb r e)⟩
    | exSet _ ih =>
      obtain ⟨u,hu,he⟩ := ih (lift f) (fun i => g i + 1)
      refine ⟨_, .exSet hu, fun r e => ?_⟩
      simp only [eval, he, shift, drop, someSet]
    | allSet _ ih =>
      obtain ⟨u,hu,he⟩ := ih (lift f) (fun i => g i + 1)
      refine ⟨_, .allSet hu, fun r e => ?_⟩
      simp only [eval, he, shift, drop, any]
  have both {p q} (hp : IsAnalytical p) (hq : IsAnalytical q) (f g : N) :
      ∃ u, IsAnalytical u ∧ ∀ (r : N) (e : E),
        eval M u r e ↔ eval M p r (e ∘ f) ∧ eval M q r (e ∘ g) := by
    induction hp generalizing f g with
    | arith h =>
      obtain ⟨u,hu,he⟩ := arith hq h g f
      exact ⟨u, hu, fun r e => (he r e).trans and_comm⟩
    | exSet _ ih =>
      obtain ⟨u,hu,he⟩ := ih (lift f) (fun i => g i + 1)
      refine ⟨_, .exSet hu, fun r e => ?_⟩
      simp only [eval, he, shift, drop, someSet]
    | allSet _ ih =>
      obtain ⟨u,hu,he⟩ := ih (lift f) (fun i => g i + 1)
      refine ⟨_, .allSet hu, fun r e => ?_⟩
      simp only [eval, he, shift, drop, any]
  have negate {p} (hp : IsAnalytical p) :
      ∃ q, IsAnalytical q ∧ ∀ (r : N) (e : E), eval M q r e ↔ ¬ eval M p r e := by
    induction hp with
    | arith h => exact ⟨_, .arith (.neg h), fun _ _ => Iff.rfl⟩
    | exSet _ ih =>
      obtain ⟨q,hq,h⟩ := ih
      exact ⟨_, .allSet hq, by simp [eval, h]⟩
    | allSet _ ih =>
      obtain ⟨q,hq,h⟩ := ih
      exact ⟨_, .exSet hq, by simp [eval, h]⟩
  have encode {p} (hp : IsAnalytical p) (f : N) (i : ℕ) :
      ∃ q, IsAnalytical q ∧ ∀ (r : N) (e : E),
        eval M q r e ↔ ∃ a, e i = {a} ∧ eval M p (consEnv a r) (e ∘ f) := by
    induction hp generalizing f i with
    | arith h =>
      obtain ⟨u,hu,he⟩ := ren h f
      have guard := IsArithmetical.and (.mem (.var 0) i)
        (.neg (.exNat (.and (.mem (.var 0) i) (.neg (.eq (.var 0) (.var 1))))))
      refine ⟨_, .arith (.exNat (.and guard hu)), fun r e => ?_⟩
      rw [eval]
      apply exists_congr
      intro a
      rw [eval, he]
      apply and_congr_left
      intro _
      change (a ∈ e i ∧ ¬ ∃ b, b ∈ e i ∧ b ≠ a) ↔ e i = {a}
      constructor
      · rintro ⟨ha, hb⟩
        ext b
        exact ⟨fun h => Classical.byContradiction fun ne => hb ⟨b,h,ne⟩,
          fun h => (Set.mem_singleton_iff.mp h).symm ▸ ha⟩
      · intro h
        simp [h]
    | exSet _ ih =>
      obtain ⟨q,hq,he⟩ := ih (lift f) (i+1)
      refine ⟨_, .exSet hq, fun r e => ?_⟩
      simp only [eval, he, shift, consEnv]
      constructor
      · rintro ⟨s,hs,a,ha,h⟩
        exact ⟨a,ha,s,hs,h⟩
      · rintro ⟨a,ha,s,hs,h⟩
        exact ⟨s,hs,a,ha,h⟩
    | allSet _ ih =>
      obtain ⟨q,hq,he⟩ := ih (lift f) (i+1)
      refine ⟨_, .allSet hq, fun r e => ?_⟩
      simp only [eval, he, shift, consEnv]
      constructor
      · intro h
        obtain ⟨a,ha,_⟩ := h _ (single 0)
        refine ⟨a,ha,fun s hs => ?_⟩
        obtain ⟨b,hb,h'⟩ := h s hs
        have eq : a = b := Set.singleton_injective (ha.symm.trans hb)
        subst b
        exact h'
      · rintro ⟨a,ha,h⟩ s hs
        exact ⟨a,ha,h s hs⟩
  have translate (p : Formula) : ∃ q, IsAnalytical q ∧
      ∀ (r : N) (e : E), eval M q r e ↔ eval M p r e := by
    induction p with
    | eq t u => exact ⟨_, .arith (.eq t u), fun _ _ => Iff.rfl⟩
    | mem t i => exact ⟨_, .arith (.mem t i), fun _ _ => Iff.rfl⟩
    | neg _ ih =>
      obtain ⟨q,hq,he⟩ := ih
      obtain ⟨u,hu,h⟩ := negate hq
      exact ⟨u,hu,fun r e => (h r e).trans (not_congr (he r e))⟩
    | and _ _ ih ig =>
      obtain ⟨q,hq,he⟩ := ih
      obtain ⟨v,hv,ve⟩ := ig
      obtain ⟨u,hu,h⟩ := both hq hv id id
      exact ⟨u,hu,fun r e => (h r e).trans (and_congr (he r e) (ve r e))⟩
    | exSet _ ih =>
      obtain ⟨q,hq,he⟩ := ih
      exact ⟨_, .exSet hq, by simp [eval, he]⟩
    | allSet _ ih =>
      obtain ⟨q,hq,he⟩ := ih
      exact ⟨_, .allSet hq, by simp [eval, he]⟩
    | exNat _ ih =>
      obtain ⟨q,hq,he⟩ := ih
      obtain ⟨u,hu,h⟩ := encode hq Nat.succ 0
      refine ⟨_, .exSet hu, fun r e => ?_⟩
      simp only [eval, h, he]
      constructor
      · rintro ⟨s,_,a,_,ha⟩
        exact ⟨a,ha⟩
      · rintro ⟨a,ha⟩
        exact ⟨_,single a,a,rfl,ha⟩
  constructor
  · intro p
    obtain ⟨q,hq,h⟩ := translate p
    exact ⟨q,hq,fun r e _ => (h r e).symm⟩
  · intro hc p _ r e he
    obtain ⟨q,hq,h⟩ := translate p
    convert! hc q hq r e he using 1
    ext n
    exact (h _ _).symm
