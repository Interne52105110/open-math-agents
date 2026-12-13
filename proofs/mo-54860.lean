import OMAStatements.S_mo_54860
import Mathlib

/-!
Transport the half-edges to a common vertex and compare their stabilizer
orbits. An edge reversal has even period. The examples use involutions
on small finite sets of half-edges.
-/

open OMA.S_mo_54860 in
theorem OMA.solution : type_of% @OMA.S_mo_54860.main := by
  have crit (Γ : TropicalCurve) (G : Type) (p : GroupOps G) (a : CurveAction Γ p) :
      QuotientHasNoFiniteLeaves a ↔
        (∀ g h k, Γ.opp h = some k → a.actH g h ≠ k) ∧
        ∀ u, HasTwoStabilizerOrbits a u := by
    apply and_congr_right
    intro _
    constructor
    · intro h u
      obtain ⟨i,j,⟨g,hg⟩,⟨f,hf⟩,hne⟩ := h u
      refine ⟨a.actH g i, a.actH f j, (a.act_anchor g i).symm.trans hg,
        (a.act_anchor f j).symm.trans hf, ?_⟩
      intro b _ eq
      apply hne
      refine ⟨p.mul (p.inv f) (p.mul b g), ?_⟩
      rw [a.actH_mul, a.actH_mul, eq, ← a.actH_mul, p.inv_mul, a.actH_one]
    · intro h u
      obtain ⟨i,j,hi,hj,hn⟩ := h u
      refine ⟨i,j,⟨p.e,(a.actV_one _).trans hi⟩,⟨p.e,(a.actV_one _).trans hj⟩,?_⟩
      rintro ⟨b,hb⟩
      apply hn b _ hb
      rw [← hi, a.act_anchor, hb, hj, hi]
  have free (Γ : TropicalCurve) (G : Type) (p : GroupOps G) (a : CurveAction Γ p)
      (hf : ∀ g u, a.actV g u = u → g = p.e)
      (hn : ∀ g h k, Γ.opp h = some k → a.actH g h ≠ k) :
      QuotientHasNoFiniteLeaves a := by
    refine (crit Γ G p a).mpr ⟨hn, ?_⟩
    intro u
    obtain ⟨i,j,hi,hj,ne⟩ := Γ.hno_leaves u
    refine ⟨i,j,hi,hj,?_⟩
    intro b hb
    rw [hf b u hb, a.actH_one]
    exact ne
  refine ⟨crit, free, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ G p a odd
    have hn (g : G) (h k : Fin Γ.numH) (hk : Γ.opp h = some k) : a.actH g h ≠ k := by
      intro eq
      have eq' := a.act_opp g h k hk
      rw [eq, Γ.hopp_symm h k hk] at eq'
      have back := (Option.some.inj eq').symm
      obtain ⟨m, hm⟩ := odd g
      have even (n : Nat) : a.actH (p.pow g (2*n)) h = h := by
        induction n with
        | zero => exact a.actH_one h
        | succ n ih =>
          rw [Nat.mul_succ, GroupOps.pow, GroupOps.pow, a.actH_mul, a.actH_mul, eq, back, ih]
      have he := even m
      have heq : a.actH (p.pow g (2*m+1)) k = h := by
        rw [GroupOps.pow, a.actH_mul, back, he]
      rw [hm, a.actH_one] at heq
      exact Γ.hopp_ne h k hk heq.symm
    exact ⟨hn, fun hf => free Γ G p a hf hn⟩
  · intro Γ G p a hc u v
    have refl (x) : sameVOrbit a x x := ⟨p.e, a.actV_one x⟩
    induction hc u v with
    | refl x => exact .orbit (refl x)
    | @step x y z h _ ih => exact .step ⟨x,y,refl x,refl y,h⟩ ih
  · let G : TropicalCurve :=
      { numV := 4
        numH := 8
        anchor := fun h => ⟨h.val / 2, by omega⟩
        weight := fun _ => 1
        opp := fun _ => none
        hweight_pos := by decide
        hopp_symm := by decide
        hopp_ne := by decide
        hopp_weight := by decide
        hno_leaves := by decide }
    let A : CurveAction G z2Group :=
      { actV := fun b u => if b then Fin.rev u else u
        actH := fun b h => if b then ⟨(3 - h.val / 2) * 2 + h.val % 2, by have h8 : G.numH = 8 := rfl; omega⟩ else h
        actV_one := by decide +revert
        actV_mul := by decide +revert
        actH_one := by decide +revert
        actH_mul := by decide +revert
        act_anchor := by decide +revert
        act_weight := by decide +revert
        act_opp := by decide +revert }
    refine ⟨G, A, rfl, ?_⟩
    unfold QuotientHasNoFiniteLeaves sameVOrbit sameHOrbit
    decide +revert
  · let G : TropicalCurve :=
      { numV := 1
        numH := 3
        anchor := fun _ => 0
        weight := fun _ => 1
        opp := fun _ => none
        hweight_pos := by decide
        hopp_symm := by decide
        hopp_ne := by decide
        hopp_weight := by decide
        hno_leaves := by decide }
    let A : CurveAction G z2Group :=
      { actV := fun _ u => u
        actH := fun b h => if b then if h = 2 then 2 else 1 - h else h
        actV_one := by decide +revert
        actV_mul := by decide +revert
        actH_one := by decide +revert
        actH_mul := by decide +revert
        act_anchor := by decide +revert
        act_weight := by decide +revert
        act_opp := by decide +revert }
    refine ⟨G, A, rfl, ?_⟩
    unfold QuotientHasNoFiniteLeaves sameVOrbit sameHOrbit
    decide +revert
  · let G : TropicalCurve :=
      { numV := 4
        numH := 8
        anchor := fun h => ⟨h.val / 2, by omega⟩
        weight := fun _ => 1
        opp := fun _ => none
        hweight_pos := by decide
        hopp_symm := by decide
        hopp_ne := by decide
        hopp_weight := by decide
        hno_leaves := by decide }
    let A : CurveAction G z2Group :=
      { actV := fun _ u => u
        actH := fun b h => if b then ⟨h.val / 2 * 2 + (1 - h.val % 2), by have h8 : G.numH = 8 := rfl; omega⟩ else h
        actV_one := by decide +revert
        actV_mul := by decide +revert
        actH_one := by decide +revert
        actH_mul := by decide +revert
        act_anchor := by decide +revert
        act_weight := by decide +revert
        act_opp := by decide +revert }
    refine ⟨G, A, rfl, ?_⟩
    unfold QuotientHasNoFiniteLeaves sameVOrbit sameHOrbit
    decide +revert
  · let G : TropicalCurve :=
      { numV := 4
        numH := 8
        anchor := fun h => ⟨h.val / 2, by omega⟩
        weight := fun _ => 1
        opp := fun h => some ⟨(3 - h.val / 2) * 2 + h.val % 2, by omega⟩
        hweight_pos := by decide
        hopp_symm := by decide
        hopp_ne := by decide
        hopp_weight := by decide
        hno_leaves := by decide }
    let A : CurveAction G z2Group :=
      { actV := fun b u => if b then Fin.rev u else u
        actH := fun b h => if b then ⟨(3 - h.val / 2) * 2 + h.val % 2, by have h8 : G.numH = 8 := rfl; omega⟩ else h
        actV_one := by decide +revert
        actV_mul := by decide +revert
        actH_one := by decide +revert
        actH_mul := by decide +revert
        act_anchor := by decide +revert
        act_weight := by decide +revert
        act_opp := by decide +revert }
    refine ⟨G, A, rfl, ?_⟩
    unfold QuotientHasNoFiniteLeaves sameVOrbit sameHOrbit
    decide +revert
