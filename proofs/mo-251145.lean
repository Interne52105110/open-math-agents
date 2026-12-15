import OMAStatements.S_mo_251145
import Mathlib

/-!
Test the first two symbols, output a bit and drain the input stack.
For a verifier the separator plays the role of the end of the word.
Changing the output equivalence complements any polynomial time test.
-/

open OMA.S_mo_251145 Turing Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_251145.main := by
  have machine (A : Type) [fin : Fintype A] (p q : Option A → Bool)
      (B : Type) (e : B → List A) :
      Nonempty (TM2ComputableInPolyTime e Computability.encodeBool
        (fun x => p (e x).head? && q (e x).tail.head?)) := by
    let G : Bool → Type := fun b => cond b Bool A
    let tm : FinTM2 := {
      K := Bool
      k₀ := false
      k₁ := true
      Γ := G
      Γk₀Fin := fin
      Λ := Bool
      main := false
      σ := Bool
      initialState := false
      m := fun b => if b then
          .pop false (fun _ x => x.isSome)
            (.branch id (.load (fun _ => false) (.goto (fun _ => true))) .halt)
        else
          .pop false (fun _ x => p x)
            (.peek false (fun v x => v && q x)
              (.push true id (.load (fun _ => false) (.goto (fun _ => true))))) }
    let cfg (l : List A) (v : Bool) : TM2.Cfg G Bool Bool :=
      ⟨some true, false, fun b => match b with
        | false => l
        | true => [v]⟩
    let step : Option tm.Cfg → Option tm.Cfg := fun c => c.bind tm.step
    have drain (v : Bool) (l : List A) :
        step^[l.length + 1] (some (cfg l v)) = some (haltList tm [v]) := by
      induction l with
      | nil =>
        change some (TM2.Cfg.mk (Γ := G) (Λ := Bool) (σ := Bool) none false _) =
          some (TM2.Cfg.mk none false _)
        congr 2
        funext b
        cases b <;> rfl
      | cons a l ih =>
        rw [List.length_cons, Function.iterate_succ_apply]
        have h : step (some (cfg (a :: l) v)) = some (cfg l v) := by
          change some (TM2.Cfg.mk (Γ := G) (Λ := Bool) (σ := Bool) (some true) false _) =
            some (TM2.Cfg.mk (some true) false _)
          congr 2
          funext b
          cases b <;> rfl
        rw [h]
        exact ih
    refine ⟨{ tm := tm
              inputAlphabet := Equiv.refl A
              outputAlphabet := Equiv.refl Bool
              time := X + 1 + 1
              outputsFun := fun x => ?_ }⟩
    refine { steps := (e x).tail.length + 1 + 1
             steps_le_m := by simp
             evals_in_steps := ?_ }
    change step^[(e x).tail.length + 1 + 1]
      (some (initList tm ((e x).map (id : A → A)))) =
      some (haltList tm [p (e x).head? && q (e x).tail.head?])
    rw [List.map_id, Function.iterate_succ_apply]
    have h : step (some (initList tm (e x))) =
        some (cfg (e x).tail (p (e x).head? && q (e x).tail.head?)) := by
      change some (TM2.Cfg.mk (Γ := G) (Λ := Bool) (σ := Bool) (some true) false _) =
        some (TM2.Cfg.mk (some true) false _)
      congr 2
      funext b
      cases b <;> rfl
    rw [h]
    exact drain _ _
  have flipBit {A C : Type} {e : C → List A} {d : C → Bool}
      (h : Nonempty (TM2ComputableInPolyTime e Computability.encodeBool d)) :
      Nonempty (TM2ComputableInPolyTime e Computability.encodeBool (fun x => !(d x))) := by
    obtain ⟨m⟩ := h
    let neg : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
    refine ⟨{ tm := m.tm
              inputAlphabet := m.inputAlphabet
              outputAlphabet := m.outputAlphabet.trans neg
              time := m.time
              outputsFun := fun x => ?_ }⟩
    change TM2OutputsInTime m.tm _ (some [m.outputAlphabet.invFun (!(!(d x)))]) _
    rw [Bool.not_not]
    exact m.outputsFun x
  let d : Word → Bool := fun l => (l.head? == some true) && l.tail.head?.isNone
  have hd : Nonempty (TM2ComputableInPolyTime id Computability.encodeBool d) :=
    machine Bool (· == some true) Option.isNone Word id
  have test (x : Word) : x ∈ oneWord ↔ d x = true := by
    match x with
    | [] => simp [oneWord, d]
    | [b] => cases b <;> simp [oneWord, d]
    | a :: b :: l => simp [oneWord, d]
  have comp {x : Word} : x ∈ oneWordᶜ ↔ (!d x) = true := by
    rw [Set.mem_compl_iff, test]; simp
  let v : Word × Word → Bool := fun x =>
    ((encodePair x).head? == some (some true)) && ((encodePair x).tail.head? == some none)
  have hv : Nonempty (TM2ComputableInPolyTime encodePair Computability.encodeBool v) :=
    machine (Option Bool) (· == some (some true)) (· == some none) _ encodePair
  have vt (x w : Word) : v (x,w) = d x := by
    match x with
    | [] => rfl
    | [b] => cases b <;> rfl
    | a :: b :: l => cases a <;> rfl
  have np : InNP oneWord := by
    refine ⟨v, 0, hv, fun x => ?_⟩
    rw [test]
    exact ⟨fun h => ⟨[], Nat.zero_le _, by rw [vt, h]⟩,
      fun ⟨w, _, h⟩ => (vt x w).symm.trans h⟩
  have npc : InNP oneWordᶜ := by
    refine ⟨_, 0, flipBit hv, fun x => ?_⟩
    rw [comp]
    constructor
    · exact fun h => ⟨[], Nat.zero_le _, by rw [vt]; exact h⟩
    · rintro ⟨w, _, h⟩
      rw [vt] at h
      exact h
  have asWord {f : Word → Bool}
      (h : Nonempty (TM2ComputableInPolyTime id Computability.encodeBool f)) :
      Nonempty (TM2ComputableInPolyTime id id (fun x => [f x])) := by
    obtain ⟨m⟩ := h
    exact ⟨⟨m.toTM2ComputableAux, m.time, m.outputsFun⟩⟩
  have reduce {A : Language} (h : InP A) : Karp A oneWord ∧ Karp A oneWordᶜ := by
    obtain ⟨f, hf, he⟩ := h
    constructor
    · refine ⟨fun x => [f x], asWord hf, fun x => ?_⟩
      simp [oneWord, he]
    · refine ⟨fun x => [!(f x)], asWord (flipBit hf), fun x => ?_⟩
      simp [oneWord, he]
  have pc : InP oneWordᶜ := ⟨_, flipBit hd, fun _ => comp⟩
  have k := (reduce pc).1
  have noinj : ¬ ∃ f : Word → Word, Reduces oneWordᶜ oneWord f ∧ Function.Injective f := by
    rintro ⟨f, h, hi⟩
    have a : f [] = [true] := (h []).mp (by simp [oneWord])
    have b : f [false] = [true] := (h [false]).mp (by simp [oneWord])
    have bad := hi (a.trans b.symm)
    cases bad
  have complete (hc : Collapse) : NPComplete oneWord ∧ NPComplete oneWordᶜ :=
    ⟨⟨np, fun A h => (reduce (hc A h)).1⟩, ⟨npc, fun A h => (reduce (hc A h)).2⟩⟩
  refine ⟨⟨d, hd, test⟩, pc, k, noinj, complete, ?_⟩
  intro hi hc
  obtain ⟨f, _, hr, hf⟩ := hi _ _ (complete hc).2 (complete hc).1 k
  exact noinj ⟨f, hr, hf⟩
