import OMAStatements.S_mo_126195
import Mathlib

/-!
Concatenation, reverse inversion and simultaneous conjugation act on
witness lists. Apply the subadditive limit theorem to powers.
-/

open OMA.S_mo_126195 in
theorem OMA.solution : type_of% @OMA.S_mo_126195.main := by
  intro G _ g h hg hh
  let c := fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹
  have best (x : G) (hx : ∃ k, IsProdComm k x) : IsProdComm (commLen x) x :=
    Nat.sInf_mem (s := {k | IsProdComm k x}) hx
  have bound {x : G} {n : ℕ} (hx : IsProdComm n x) : commLen x ≤ n :=
    Nat.sInf_le (s := {k | IsProdComm k x}) hx
  have join (x y : G) (hx : ∃ k, IsProdComm k x) (hy : ∃ k, IsProdComm k y) :
      IsProdComm (commLen x + commLen y) (x * y) := by
    obtain ⟨l, hl, el⟩ := best x hx
    obtain ⟨r, hr, er⟩ := best y hy
    exact ⟨l ++ r, by rw [List.length_append, hl, hr],
      by rw [List.map_append, List.prod_append, el, er]⟩
  have inv (x : G) (hx : ∃ k, IsProdComm k x) : IsProdComm (commLen x) x⁻¹ := by
    obtain ⟨l, hl, el⟩ := best x hx
    refine ⟨l.reverse.map Prod.swap, by simp [hl], ?_⟩
    rw [← el]
    change ((l.reverse.map Prod.swap).map c).prod = (l.map c).prod⁻¹
    clear hl el
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.reverse_cons, List.map_append, List.map_append, List.prod_append, ih]
      simp [c, mul_assoc]
  have conj (x a : G) (hx : ∃ k, IsProdComm k x) :
      IsProdComm (commLen x) (a * x * a⁻¹) := by
    obtain ⟨l, hl, el⟩ := best x hx
    let e := MulAut.conj a
    refine ⟨l.map (Prod.map e e), by simp [hl], ?_⟩
    rw [← el]
    change ((l.map (Prod.map e e)).map c).prod = e (l.map c).prod
    rw [map_list_prod, List.map_map, List.map_map]
    congr 2
    funext p
    simp [Function.comp, c]
  refine ⟨bound (join g h hg hh), le_antisymm (bound (inv g hg)) ?_, ?_, ?_⟩
  · simpa using bound (inv g⁻¹ ⟨_, inv g hg⟩)
  · intro a
    apply le_antisymm (bound (conj g a hg))
    simpa [mul_assoc] using bound (conj _ a⁻¹ ⟨_, conj g a hg⟩)
  · have hp (n : ℕ) : ∃ k, IsProdComm k (g ^ n) := by
      induction n with
      | zero => exact ⟨0, [], rfl, by simp⟩
      | succ n ih =>
        rw [pow_succ]
        exact ⟨_, join _ _ ih hg⟩
    have hs : Subadditive (fun n => (commLen (g ^ n) : ℝ)) := by
      intro i j
      dsimp only
      rw [pow_add]
      exact_mod_cast bound (join _ _ (hp i) (hp j))
    have hb : BddBelow (Set.range fun n : ℕ => (commLen (g ^ n) : ℝ) / n) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨n, rfl⟩
      positivity
    have ht := hs.tendsto_lim hb
    unfold Subadditive.lim at ht
    exact ht
