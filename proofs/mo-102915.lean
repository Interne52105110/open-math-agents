import OMAStatements.S_mo_102915
import Mathlib

/-!
Every part is elementary.  The general part is abelian-group bookkeeping: we turn the
axioms of `G2` into a local `AddCommGroup` instance so that `abel` does the rearrangements,
and characters in the dual kernel are constant on cosets because `y1 = (y1 - y2) + y2`.
The concrete parts over `Fin 3` are finite checks by `decide`; for the surjectivity of
the evaluation map we take `g = f 1` and use additivity at `(0,0)` and `(1,1)`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_102915.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro J1 J2 G1 G2 phiPull phiPush d hφ h x hx
    rw [← h x, hx]
    exact hφ.1
  · intro P1 P2 M G1 G2 GM phiPush h2 hM hφ
    obtain ⟨a2, z2, z2', c2, n2⟩ := h2
    obtain ⟨_, zM, _, _, _⟩ := hM
    obtain ⟨φ0, φa, φn⟩ := hφ
    let _ : Add P2 := ⟨G2.add⟩
    let _ : Zero P2 := ⟨G2.zero⟩
    let _ : Neg P2 := ⟨G2.neg⟩
    let iG : AddGroup P2 := AddGroup.ofLeftAxioms a2 z2 (fun x => (c2 _ _).trans (n2 x))
    let _ : AddCommGroup P2 := { iG with add_comm := c2 }
    have hadd : ∀ a b : P2, G2.add a b = a + b := fun _ _ => rfl
    have hneg : ∀ a : P2, G2.neg a = -a := fun _ => rfl
    have hcl : ∀ chi : P2 → M, OMA.S_mo_102915.InDualKer G2 GM phiPush chi →
        ∀ y1 y2 : P2, OMA.S_mo_102915.CosetRel G2 phiPush y1 y2 → chi y1 = chi y2 := by
      rintro chi ⟨⟨_, ca, _⟩, hk⟩ y1 y2 ⟨x, hx⟩
      have e : y1 = G2.add (G2.add y1 (G2.neg y2)) y2 := by
        simp only [hadd, hneg]
        abel
      rw [e, ca, hx, hk, zM]
    refine ⟨⟨?_, ?_, ?_⟩, hcl, ?_, ?_, ?_⟩
    · intro y
      exact ⟨G1.zero, by rw [n2, φ0]⟩
    · rintro y1 y2 ⟨x, hx⟩
      refine ⟨G1.neg x, ?_⟩
      rw [φn, ← hx]
      simp only [hadd, hneg]
      abel
    · rintro y1 y2 y3 ⟨x, hx⟩ ⟨x', hx'⟩
      refine ⟨G1.add x x', ?_⟩
      rw [φa, ← hx, ← hx']
      simp only [hadd, hneg]
      abel
    · intro y1 y2 chi h
      exact h.1.2.1 y1 y2
    · intro x chi h
      exact h.2 x
    · intro hsep y1 y2
      exact ⟨hsep y1 y2, fun h chi hchi => hcl chi hchi y1 y2 h⟩
  · decide
  · decide
  · decide
  · decide
  · intro f hf
    have key : ∀ a b c : Fin 3, a = a + a → c = b + b →
        0 * b = a ∧ 1 * b = b ∧ 2 * b = c := by decide
    have e0 : f 0 = f 0 + f 0 := hf 0 0
    have e2 : f 2 = f 1 + f 1 := hf 1 1
    obtain ⟨k0, k1, k2⟩ := key _ _ _ e0 e2
    refine ⟨f 1, fun c1 => ?_⟩
    fin_cases c1
    exacts [k0, k1, k2]
  · decide
  · decide
