import OMAStatements.S_mo_163258
import Mathlib

/-!
Completeness selects a coordinate preserving incompatibilities. Count the
possible forced values separately for each natural number. In the last
ultrapower use the finite initial segments of each binary sequence.
-/

open OMA.S_mo_163258 in
theorem OMA.solution : type_of% @OMA.S_mo_163258.main := by
  classical
  have pick {κ : Type} (U : OMA.S_mo_163258.Ultrafilter κ) {A : κ → Prop}
      (h : U.sets A) : ∃ a, A a := by
    by_contra hn
    exact U.empty_not_mem (U.upward h fun a ha => hn ⟨a,ha⟩)
  have reduce (P : ForcingPoset) {κ I : Type} (U : OMA.S_mo_163258.Ultrafilter κ)
      (hc : CompleteFor U (I × I)) (f : I → (ultPoset P U).P) :
      ∃ g : I → P.P, ∀ i j, Compat P (g i) (g j) →
        Compat (ultPoset P U) (f i) (f j) := by
    have rep (i : I) : ∃ r : κ → P.P, Quot.mk (UltEq P U) r = f i :=
      Quot.exists_rep (f i)
    choose r hr using rep
    let A := fun ij : I × I => fun a : κ => Compat P (r ij.1 a) (r ij.2 a) →
      Compat (ultPoset P U) (f ij.1) (f ij.2)
    have large (ij : I × I) : U.sets (A ij) := by
      rcases ij with ⟨i,j⟩
      rcases U.ultra (fun a => Compat P (r i a) (r j a)) with h | h
      · have aux (a : κ) : ∃ p, Compat P (r i a) (r j a) →
            P.le p (r i a) ∧ P.le p (r j a) := by
          by_cases ha : Compat P (r i a) (r j a)
          · obtain ⟨p,hp⟩ := ha
            exact ⟨p,fun _ => hp⟩
          exact ⟨r i a,fun e => (ha e).elim⟩
        choose p hp using aux
        apply U.upward U.univ_mem
        intro a _ _
        change Compat (ultPoset P U) (f i) (f j)
        rw [← hr, ← hr]
        exact ⟨Quot.mk (UltEq P U) p, U.upward h (fun b hb => (hp b hb).1),
          U.upward h (fun b hb => (hp b hb).2)⟩
      · exact U.upward h fun _ hn e => (hn e).elim
    obtain ⟨a,ha⟩ := pick U (hc A large)
    exact ⟨fun i => r i a, fun i j => ha (i,j)⟩
  have small (P : ForcingPoset) (cc : HasCCC P) (β : Type) (hu : IsUncountable β)
      (n : β → ℕ) (g : β → P.P)
      (h : ∀ i j, n i = n j → Compat P (g i) (g j) → i = j) : False := by
    have aux (k : ℕ) := cc (fun p => ∃ i, n i = k ∧ g i = p) (by
      rintro _ _ ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ ne e
      exact ne (congrArg g (h i j (hi.trans hj.symm) e)))
    unfold IsCountablePred at aux
    choose e he using aux
    choose m hm using fun i => he (n i) (g i) ⟨i,rfl,rfl⟩
    have inj : Function.Injective (fun i => (n i, m i)) := by
      intro i j eq
      obtain ⟨hn,hm'⟩ := Prod.mk.inj eq
      have E := hm i
      rw [hn, hm', hm j] at E
      apply h i j hn
      rw [Option.some.inj E]
      exact ⟨_,P.le_refl _,P.le_refl _⟩
    have : Countable β := inj.countable
    obtain ⟨d,hd⟩ := exists_surjective_nat (Option β)
    exact hu ⟨d, fun b => hd (some b)⟩
  have names (P : ForcingPoset) (β : Type) (p : P.P) (N : ForcingFunName P β)
      (hs : ForcesSurj N) : ∃ (n : β → ℕ) (f : β → P.P),
      ∀ i j, n i = n j → Compat P (f i) (f j) → i = j := by
    choose f hf using fun b => hs b p
    choose n hn using fun b => (hf b).2
    refine ⟨n,f,?_⟩
    intro i j e
    exact N.forces_unique (hn i) (e.symm ▸ hn j)
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro P κ U p q
    constructor
    · change U.sets (fun _ => P.le p q) ↔ _
      exact ⟨fun h => (pick U h).choose_spec, fun h => U.upward U.univ_mem fun _ _ => h⟩
    · constructor
      · rintro ⟨x,h,k⟩
        obtain ⟨r,rfl⟩ := Quot.exists_rep x
        change U.sets (fun a => P.le (r a) p) at h
        change U.sets (fun a => P.le (r a) q) at k
        obtain ⟨a,ha⟩ := pick U (U.inter_mem h k)
        exact ⟨r a,ha⟩
      · rintro ⟨r,h,k⟩
        exact ⟨diagEmbed P U r, U.upward U.univ_mem (fun _ _ => h),
          U.upward U.univ_mem (fun _ _ => k)⟩
  · rintro P κ I U hc cc ⟨f,h⟩
    obtain ⟨g,hg⟩ := reduce P U hc f
    exact cc ⟨g, fun i j ne e => h i j ne (hg i j e)⟩
  · rintro P β ⟨p⟩ cc hu N hs
    obtain ⟨n,f,h⟩ := names P β p N hs
    exact small P cc β hu n f h
  · rintro P κ β U ⟨p⟩ cc hu hc N hs
    obtain ⟨n,f,h⟩ := names _ β (diagEmbed P U p) N hs
    obtain ⟨g,hg⟩ := reduce P U hc f
    exact small P cc β hu n g fun i j e c => h i j e (hg i j c)
  · intro A _
    obtain ⟨d,hd⟩ := exists_surjective_nat (Option (Option (Σ n : ℕ, Fin (2 ^ n))))
    exact ⟨d,fun x _ => hd (some x)⟩
  · rintro ⟨f,h⟩
    have inj : Function.Injective f := by
      intro x y e
      by_contra ne
      apply h x y ne
      rw [e]
      exact ⟨_,cantorAtomPoset.le_refl _,cantorAtomPoset.le_refl _⟩
    change Function.Injective (f : (ℕ → Bool) → Option (Σ n : ℕ, Fin (2 ^ n))) at inj
    have : Countable cantorAtomPoset.P := by
      change Countable (Option (Σ n : ℕ, Fin (2 ^ n)))
      infer_instance
    have : Countable (ℕ → Bool) := inj.countable
    obtain ⟨d,hd⟩ := exists_surjective_nat (ℕ → Bool)
    obtain ⟨i,hi⟩ := hd (fun j => !(d j j))
    have e : d i i = !(d i i) := congrFun hi i
    cases h : d i i <;> simp [h] at e
  · intro U hu cc
    let enc (n : ℕ) := Fintype.equivFinOfCardEq
      (show Fintype.card (Fin n → Bool) = 2 ^ n by simp)
    let r (x : ℕ → Bool) (n : ℕ) : cantorAtomPoset.P :=
      some ⟨n,enc n (fun i => x i.val)⟩
    apply cc
    refine ⟨fun x => Quot.mk (UltEq cantorAtomPoset U) (r x), ?_⟩
    rintro x y ne ⟨p,h,k⟩
    obtain ⟨f,rfl⟩ := Quot.exists_rep p
    change U.sets (fun n => cantorAtomPoset.le (f n) (r x n)) at h
    change U.sets (fun n => cantorAtomPoset.le (f n) (r y n)) at k
    apply ne
    funext i
    obtain ⟨n,hn,hx,hy⟩ := pick U (U.inter_mem (hu (i+1)) (U.inter_mem h k))
    have e : r x n = r y n :=
      (hx.resolve_left (by simp [r])).symm.trans (hy.resolve_left (by simp [r]))
    have eq := Option.some.inj e
    have ev := (enc n).injective (eq_of_heq (Sigma.mk.inj eq).2)
    exact congrFun ev ⟨i,hn⟩
