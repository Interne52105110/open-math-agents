import OMAStatements.S_mo_371292
import Mathlib

/-!
Monos of countable sets are the injections (test against `Unit`), subsets are classified by
their subtypes, two injections with equal ranges differ by an equivalence built from
`Equiv.ofInjective`, `Bool` classifies subsets via `decide`, the quantale laws are set identities,
and no `ev : E → ℕ → Bool` with `E` countable is onto, by Cantor's diagonal argument.
-/

theorem OMA.solution : type_of% @OMA.S_mo_371292.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A X _ _ m
    constructor
    · intro h a b hab
      have := h Unit (fun _ => a) (fun _ => b) (funext fun _ => hab)
      exact congrFun this ()
    · intro hm T _ f g hfg
      funext t
      exact hm (congrFun hfg t)
  · intro X _ s
    exact ⟨↥s, inferInstance, Subtype.val, Subtype.val_injective, Subtype.range_val⟩
  · intro A B X _ _ _ m n hm hn
    constructor
    · intro h
      refine ⟨(Equiv.ofInjective m hm).trans ((Equiv.setCongr h).trans (Equiv.ofInjective n hn).symm),
        funext fun a => ?_⟩
      exact Equiv.apply_ofInjective_symm hn _
    · rintro ⟨e, rfl⟩
      exact e.surjective.range_comp n
  · refine ⟨fun X _ => ⟨fun s x => decide (x ∈ s), fun f => {x | f x = true}, ?_, ?_⟩, ?_, ?_⟩
    · intro s
      ext x
      simp
    · intro f
      funext x
      simp
    · intro X _ s
      ext x
      simp
    · intro X Y _ _ f s
      rfl
  · intro X _ a b c
    refine ⟨Set.inter_assoc a b c, Set.inter_comm a b, Set.inter_univ a, fun S => ?_⟩
    ext x
    constructor
    · rintro ⟨ha, t, ht, hxt⟩
      exact ⟨a ∩ t, ⟨t, ht, rfl⟩, ha, hxt⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, ha, hxt⟩
      exact ⟨ha, t, ht, hxt⟩
  · intro X Y _ _ f a b S
    refine ⟨rfl, rfl, ?_⟩
    ext x
    constructor
    · rintro ⟨t, ht, hxt⟩
      exact ⟨f ⁻¹' t, ⟨t, ht, rfl⟩, hxt⟩
    · rintro ⟨_, ⟨t, ht, rfl⟩, hxt⟩
      exact ⟨t, ht, hxt⟩
  · intro E _ ev hsurj
    obtain ⟨e₀, -⟩ := hsurj (fun _ => true)
    have : Nonempty E := ⟨e₀⟩
    obtain ⟨g, hg⟩ := exists_surjective_nat E
    obtain ⟨e, he⟩ := hsurj (fun k => !(ev (g k) k))
    obtain ⟨n, rfl⟩ := hg e
    have h2 : ev (g n) n = !(ev (g n) n) := congrFun he n
    revert h2
    cases ev (g n) n <;> decide
