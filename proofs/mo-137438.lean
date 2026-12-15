import OMAStatements.S_mo_137438
import Mathlib

/-!
Use quotient induction for orbit separation and the two universal properties
for uniqueness. Interpret the unit operations as a commutative group.
For integer points, equality of squares gives the two possible signs.
-/

open OMA.S_mo_137438 in
theorem OMA.solution : type_of% @OMA.S_mo_137438.main := by
  have sep (G V I Z : Type) (A : GroupAction G V) (F : I → V → Z)
      (hF : ∀ i, isGInvariant A (F i)) :
      separatesOrbits A F ↔ Function.Injective (inducedModuliMap A F hF) := by
    constructor
    · intro h a b
      refine Quotient.inductionOn₂ a b ?_
      intro x y e
      exact Quotient.sound (h x y (fun i => congrFun e i))
    · intro h x y e
      apply Quotient.exact (s := orbitSetoid A)
      exact @h (coarseProj A x) (coarseProj A y) (funext e)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G V A
    have left (h : G) (x : V) : A.act (A.inv h) (A.act h x) = x := by
      rw [← A.act_mul, A.mul_left_inv, A.act_one]
    have univ : isCategoricalQuotient A (coarseProj A) := by
      refine ⟨fun g x => Eq.symm (Quotient.sound (show orbitRel A x (A.act g x) from
        ⟨g, rfl⟩)), ?_⟩
      intro Z f hf
      refine ⟨Quotient.lift f ?_, fun _ => rfl, ?_⟩
      · rintro x y ⟨g, hg⟩
        exact (hf g x).symm.trans (congrArg f hg)
      · intro g hg
        funext a
        exact Quotient.inductionOn a hg
    refine ⟨A.act_one, ?_, ?_, ?_, fun _ _ => ⟨Quotient.exact, fun e => Quotient.sound (s := orbitSetoid A) e⟩, univ, ?_⟩
    · intro x g h hg hh
      unfold stab at hg hh ⊢
      rw [A.act_mul, hh, hg]
    · intro x g hg
      exact (congrArg (A.act (A.inv g)) hg.symm).trans (left g x)
    · rintro x _ h g rfl
      unfold stab
      rw [A.act_mul, A.act_mul]
      have inj : Function.Injective (A.act (A.inv h)) :=
        Function.LeftInverse.injective (left (A.inv h))
      exact ⟨fun e => (congrArg _ e).trans (left h x), fun e => inj (e.trans (left h x).symm)⟩
    · intro M π hπ
      obtain ⟨f, hf, uf⟩ := univ.2 M π hπ.1
      obtain ⟨g, hg, _⟩ := hπ.2 _ _ univ.1
      have fg : f ∘ g = id := by
        obtain ⟨_, _, u⟩ := hπ.2 M π hπ.1
        exact (u (f ∘ g) (fun x => (congrArg f (hg x)).trans (hf x))).trans (u id (fun _ => rfl)).symm
      have gf : Function.LeftInverse g f := by
        intro a
        exact Quotient.inductionOn a (fun x => (congrArg g (hf x)).trans (hg x))
      exact ⟨f, ⟨hf, fun _ _ e => gf.injective e, fun y => ⟨g y, congrFun fg y⟩⟩, uf⟩
  · intro G V U A B
    let _ : Mul U := ⟨B.mul⟩
    let _ : Inv U := ⟨B.inv⟩
    let _ : One U := ⟨B.one⟩
    let _ : CommGroup U :=
      { Group.ofLeftAxioms B.mul_assoc B.one_mul B.mul_left_inv with mul_comm := B.mul_comm }
    have rat (l k : G → V → U) (hl : isLinearization A B l) (hk : isLinearization A B k) :
        isLinearization A B (ratioLin B l k) := by
      constructor
      · intro x
        unfold ratioLin
        rw [hl.1, hk.1]
        exact mul_inv_cancel (1 : U)
      · intro g h x
        unfold ratioLin
        rw [hl.2, hk.2]
        change (l g (A.act h x) * l h x) * (k g (A.act h x) * k h x)⁻¹ =
          l g (A.act h x) * (k g (A.act h x))⁻¹ * (l h x * (k h x)⁻¹)
        rw [mul_inv_rev]
        ac_rfl
    refine ⟨?_, rat, ?_, ?_, ?_⟩
    · intro l χ hl hc
      constructor
      · intro x
        unfold twistLin
        rw [hc.1, hl.1, B.one_mul]
      · intro g h x
        unfold twistLin
        rw [hc.2, hl.2]
        exact mul_mul_mul_comm (χ g) (χ h) (l g (A.act h x)) (l h x)
    · intro l k x hl hk e
      have r := rat l k hl hk
      refine ⟨r.1 x, fun g h => ?_⟩
      dsimp only
      rw [r.2, e g (A.act h x) x]
    · intro s
      constructor
      · intro x
        unfold coboundaryLin
        rw [A.act_one]
        exact mul_inv_cancel (s x)
      · intro g h x
        unfold coboundaryLin
        rw [A.act_mul]
        change s (A.act g (A.act h x)) * (s x)⁻¹ =
          s (A.act g (A.act h x)) * (s (A.act h x))⁻¹ * (s (A.act h x) * (s x)⁻¹)
        rw [mul_assoc, inv_mul_cancel_left]
    · intro l s
      apply forall_congr'
      intro g
      apply forall_congr'
      intro x
      change l g x * s x = s (A.act g x) ↔ l g x = s (A.act g x) * (s x)⁻¹
      rw [eq_mul_inv_iff_mul_eq]
  · intro G V I Z A F hF
    exact ⟨fun h _ _ e => (sep G V I Z A F hF).mp h e,
      fun h => (sep G V I Z A F hF).mpr (fun {_ _} => h _ _)⟩
  · have hs : separatesOrbits signAction (fun _ : Unit => fun x => x * x) := by
      intro x y e
      have h : (x - y) * (x + y) = 0 := by
        have he : x * x = y * y := e ()
        linear_combination he
      rcases mul_eq_zero.mp h with h | h
      · exact ⟨false, sub_eq_zero.mp h⟩
      · exact ⟨true, show -x = y by omega⟩
    refine ⟨⟨rfl, by simp [stab, signAction]⟩, ?_, ?_, hs, ?_⟩
    · intro x hx g
      cases g <;> simp [stab, signAction]
      omega
    · intro g x
      cases g <;> simp [signAction]
    · intro h a b e
      exact (sep _ _ Unit ℤ signAction (fun _ x => x * x) h).mp hs e
