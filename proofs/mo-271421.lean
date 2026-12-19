import OMAStatements.S_mo_271421
import Mathlib

/-!
Part 1 is pure order/group bookkeeping: a rational Borel is a minimal rational parabolic,
all minimal rational parabolics are conjugate, and Bruhat uniqueness handles formulation 3.
Lang's theorem gives a Frobenius-fixed point of the Borel variety, towers are lifted by
iterating `liftStep`, and Hensel lifting uses the fixed-derivative Newton map
`x ↦ x - u f(x)` with the Taylor-type divisibility `(y-x)^2 ∣ f y - f x - (y-x) f'(x)`.
The examples are a trivial system and a system on `Option Bool` with a swapped pair of Borels.
-/

open OMA.S_mo_271421 in
theorem OMA.solution : type_of% @OMA.S_mo_271421.main := by
  have csymm : ∀ (S : ReductiveParabolicSystem) (x y : S.P),
      AreConjugate S.conj x y → AreConjugate S.conj y x := by
    rintro S _ _ ⟨g, rfl⟩
    exact ⟨S.geomG.inv g, by rw [← S.conj.mul_smul, S.geomG.inv_mul_cancel, S.conj.one_smul]⟩
  have ctrans : ∀ (S : ReductiveParabolicSystem) (x y z : S.P),
      AreConjugate S.conj x y → AreConjugate S.conj y z → AreConjugate S.conj x z := by
    rintro S x _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
    exact ⟨S.geomG.mul h g, S.conj.mul_smul h g x⟩
  have P1 : ∀ S : ReductiveParabolicSystem,
      (IsQuasiSplit S ↔ Form1EveryMinSolvable S) ∧ (IsQuasiSplit S ↔ Form1SomeMinSolvable S) ∧
      (IsQuasiSplit S ↔ Form3GaloisConjClass S) := by
    intro S
    have h01 : IsQuasiSplit S → Form1EveryMinSolvable S := by
      rintro ⟨b, hb, hbf⟩ p ⟨hpf, hpmin⟩
      obtain ⟨g, rfl⟩ := S.minFParabolic_conj b p hbf
        (fun q _ hq => S.borel_minimal b q hb hq) hpf hpmin
      exact S.isBorel_of_conj g b hb
    have h1s : Form1EveryMinSolvable S → Form1SomeMinSolvable S := by
      intro h
      obtain ⟨p, hpf, hpmin⟩ := S.minFParabolic_exists
      exact ⟨p, ⟨hpf, hpmin⟩, h p ⟨hpf, hpmin⟩⟩
    have hs0 : Form1SomeMinSolvable S → IsQuasiSplit S := by
      rintro ⟨p, ⟨hpf, _⟩, hpb⟩
      exact ⟨p, hpb, hpf⟩
    have h30 : Form3GaloisConjClass S → IsQuasiSplit S := by
      intro h
      obtain ⟨b, hb⟩ := S.borel_exists
      obtain ⟨q, hqf, g, rfl⟩ := h b (fun γ => S.borel_conj _ _ (S.isBorel_of_gal γ b hb) hb)
      exact ⟨S.conj.smul g b, S.isBorel_of_conj g b hb, hqf⟩
    have h03 : IsQuasiSplit S → Form3GaloisConjClass S := by
      rintro ⟨b₀, hb₀, hb₀f⟩ p hp
      obtain ⟨b, hb, hbp⟩ := S.borel_le_of_parabolic p
      obtain ⟨g, hg⟩ := S.borel_conj b b₀ hb hb₀
      have hle : S.le b₀ (S.conj.smul g p) := by
        have h := S.conj_le g b p hbp
        rwa [hg] at h
      refine ⟨S.conj.smul g p, fun γ => ?_, g, rfl⟩
      have hle' : S.le b₀ (S.galAct.smul γ (S.conj.smul g p)) := by
        have h := S.gal_le γ _ _ hle
        rwa [hb₀f γ] at h
      have h1 : AreConjugate S.conj p (S.conj.smul g p) := ⟨g, rfl⟩
      have h2 := S.gal_conj_preserve γ _ _ h1
      exact S.std_conj_unique b₀ _ _ hb₀ hle' hle
        (ctrans S _ _ _ (csymm S _ _ h2) (ctrans S _ _ _ (hp γ) h1))
    exact ⟨⟨h01, fun h => hs0 (h1s h)⟩, ⟨fun h => h1s (h01 h), hs0⟩, ⟨h03, h30⟩⟩
  have form2 : ∀ (S : ReductiveParabolicSystem) (T : TitsIndexData S),
      IsQuasiSplit S ↔ Form2NoTrivialSimpleRoot T := by
    intro S T
    obtain ⟨p, hpf, hpmin⟩ := S.minFParabolic_exists
    have hp : IsMinFParabolic S p := ⟨hpf, hpmin⟩
    constructor
    · intro hq
      exact (T.minParabolic_isBorel_iff p hp).mp ((P1 S).1.mp hq p hp)
    · intro h2
      exact (P1 S).2.1.mpr ⟨p, hp, (T.minParabolic_isBorel_iff p hp).mpr h2⟩
  have titsOf : ∀ S : ReductiveParabolicSystem, TitsIndexData S := fun S =>
    ⟨Unit, fun _ => ¬ IsQuasiSplit S, fun p hp =>
      ⟨fun hb _ h => h ⟨p, hb, hp.1⟩, fun h => (P1 S).1.mp (not_not.mp (h ())) p hp⟩⟩
  have lang_fixed : ∀ H : FrobGrp, LangSurjective H →
      ∀ B : FrobBorelVariety H, ∃ b : B.Pt, B.frobPt b = b := by
    intro H hL B
    obtain ⟨b, -⟩ := B.nonempty
    obtain ⟨g, hg⟩ := B.transitive b (B.frobPt b)
    obtain ⟨h, hh⟩ := hL (H.grp.inv g)
    have hh' : H.grp.mul (H.grp.inv h) (H.frob h) = H.grp.inv g := hh
    have hF : H.frob h = H.grp.mul h (H.grp.inv g) := by
      rw [← hh', ← H.grp.mul_assoc, H.grp.mul_inv_cancel, H.grp.one_mul]
    refine ⟨B.act.smul h b, ?_⟩
    rw [B.frob_compat, ← hg, ← B.act.mul_smul, hF, H.grp.mul_assoc, H.grp.inv_mul_cancel,
      H.grp.mul_one]
  have tower : ∀ (T : SmoothLiftingTower) (x₀ : T.pts 0), ∃ L : TowerLimitPoint T, L.val 0 = x₀ := by
    intro T x₀
    let v : ∀ n, T.pts n := fun n => Nat.rec (motive := fun n => T.pts n) x₀
      (fun k x => T.liftStep k x) n
    exact ⟨⟨v, fun n => T.proj_liftStep n (v n)⟩, rfl⟩
  have global : ∀ (Place : Type) (M : GlobalReductiveModel Place) (v : Place),
      v ∉ M.badPlaces → IsQuasiSplit (M.localSys v) := by
    intro Place M v hv
    obtain ⟨D, hD⟩ := M.goodData v hv
    obtain ⟨b, hb⟩ := lang_fixed D.frobG D.langSurj D.frobBorel
    obtain ⟨L, -⟩ := tower D.borelTower (D.specialFiberToTower b hb)
    obtain ⟨c, hc1, hc2⟩ := D.integralToRationalBorel L
    rw [← hD]
    exact ⟨c, hc1, hc2⟩
  -- polynomial calculus
  have A : ∀ (cs : List Int) (k : Nat) (x : Int),
      evalPoly (derivPolyAux (k + 1) cs) x = evalPoly (derivPolyAux k cs) x + evalPoly cs x := by
    intro cs
    induction cs with
    | nil => intro _ _; simp [derivPolyAux, evalPoly]
    | cons c cs ih =>
      intro k x
      simp only [derivPolyAux, evalPoly, Int.ofNat_eq_natCast]
      rw [ih (k + 1) x]
      push_cast
      ring
  have B : ∀ (cs : List Int) (x : Int),
      evalPoly (derivPolyAux 0 cs) x = x * evalPoly (derivPoly cs) x := by
    intro cs x
    cases cs with
    | nil => simp [derivPolyAux, derivPoly, evalPoly]
    | cons _ _ => simp [derivPolyAux, derivPoly, evalPoly]
  have C : ∀ (c : Int) (cs : List Int) (x : Int),
      evalPoly (derivPoly (c :: cs)) x = x * evalPoly (derivPoly cs) x + evalPoly cs x := by
    intro c cs x
    have h := A cs 0 x
    rw [B cs x] at h
    exact h
  have L1 : ∀ (cs : List Int) (x y : Int), (y - x) ∣ evalPoly cs y - evalPoly cs x := by
    intro cs
    induction cs with
    | nil => intro _ _; simp [evalPoly]
    | cons c cs ih =>
      intro x y
      obtain ⟨k, hk⟩ := ih x y
      exact ⟨evalPoly cs y + x * k, by simp only [evalPoly]; linear_combination x * hk⟩
  have L2 : ∀ (cs : List Int) (x y : Int),
      (y - x) ^ 2 ∣ evalPoly cs y - evalPoly cs x - (y - x) * evalPoly (derivPoly cs) x := by
    intro cs
    induction cs with
    | nil => intro _ _; simp [evalPoly, derivPoly]
    | cons c cs ih =>
      intro x y
      obtain ⟨k, hk⟩ := L1 cs x y
      obtain ⟨m, hm⟩ := ih x y
      refine ⟨k + x * m, ?_⟩
      rw [C c cs x]
      simp only [evalPoly]
      linear_combination (y - x) * hk + x * hm
  have hensel : ∀ (f : List Int) (m : Nat) (a₀ u : Int),
      (Int.ofNat m ∣ evalPoly f a₀) →
      (Int.ofNat m ∣ (u * evalPoly (derivPoly f) a₀ - 1)) →
      ∃ a : Nat → Int,
        a 0 = a₀ ∧
        (∀ n : Nat, Int.ofNat (m ^ (n + 1)) ∣ evalPoly f (a n)) ∧
        (∀ n : Nat, Int.ofNat (m ^ (n + 1)) ∣ (a (n + 1) - a n)) := by
    intro f m a₀ u h0 h1
    rw [Int.ofNat_eq_natCast] at h0 h1
    obtain ⟨s₀, hs₀⟩ := h1
    obtain ⟨g, hg⟩ : ∃ g : ℤ → ℤ, ∀ x, g x = x - u * evalPoly f x := ⟨_, fun _ => rfl⟩
    have key : ∀ n : ℕ, (m : ℤ) ∣ g^[n] a₀ - a₀ ∧ (m : ℤ) ^ (n + 1) ∣ evalPoly f (g^[n] a₀) := by
      intro n
      induction n with
      | zero => exact ⟨by simp, by simpa using h0⟩
      | succ n ih =>
        obtain ⟨⟨w, hw⟩, ⟨t, ht⟩⟩ := ih
        rw [show g^[n + 1] a₀ = g (g^[n] a₀) from Function.iterate_succ_apply' g n a₀]
        set x := g^[n] a₀
        rw [hg]
        obtain ⟨r, hr⟩ := L1 (derivPoly f) a₀ x
        obtain ⟨q, hq⟩ := L2 f x (x - u * evalPoly f x)
        refine ⟨⟨w - u * (m : ℤ) ^ n * t, by linear_combination hw - u * ht⟩,
          ⟨-t * s₀ - t * u * w * r + u ^ 2 * (m : ℤ) ^ n * t ^ 2 * q, ?_⟩⟩
        linear_combination hq - evalPoly f x * hs₀ - evalPoly f x * u * r * hw
          - evalPoly f x * u * hr
          + (-(m : ℤ) * s₀ - u * m * w * r + u ^ 2 * q * (evalPoly f x + (m : ℤ) ^ (n + 1) * t)) * ht
    refine ⟨fun n => g^[n] a₀, rfl, fun n => ?_, fun n => ?_⟩
    · rw [Int.ofNat_eq_natCast, Nat.cast_pow]
      exact (key n).2
    · rw [Int.ofNat_eq_natCast, Nat.cast_pow]
      obtain ⟨t, ht⟩ := (key n).2
      refine ⟨-u * t, ?_⟩
      show g^[n + 1] a₀ - g^[n] a₀ = _
      rw [show g^[n + 1] a₀ = g (g^[n] a₀) from Function.iterate_succ_apply' g n a₀, hg]
      linear_combination -u * ht
  -- concrete systems
  obtain ⟨S₁, hS₁⟩ : ∃ S : ReductiveParabolicSystem, IsQuasiSplit S :=
    ⟨{ geomG := ⟨Unit, (), fun _ _ => (), fun _ => (), fun _ _ _ => rfl, fun _ => rfl,
          fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
       gal := ⟨Unit, (), fun _ _ => (), fun _ => (), fun _ _ _ => rfl, fun _ => rfl,
          fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
       P := Unit
       le := fun _ _ => True
       isBorel := fun _ => True
       top := ()
       conj := ⟨fun _ x => x, fun _ => rfl, fun _ _ _ => rfl⟩
       galAct := ⟨fun _ x => x, fun _ => rfl, fun _ _ _ => rfl⟩
       le_refl := fun _ => trivial
       le_antisymm := fun _ _ _ _ => rfl
       le_trans := fun _ _ _ _ _ => trivial
       le_top := fun _ => trivial
       top_fixed := fun _ => rfl
       borel_exists := ⟨(), trivial⟩
       borel_minimal := fun _ _ _ _ => rfl
       borel_le_of_parabolic := fun _ => ⟨(), trivial, trivial⟩
       borel_conj := fun _ _ _ _ => ⟨(), rfl⟩
       isBorel_of_conj := fun _ _ _ => trivial
       isBorel_of_gal := fun _ _ _ => trivial
       gal_le := fun _ _ _ _ => trivial
       conj_le := fun _ _ _ _ => trivial
       gal_conj_preserve := fun _ _ _ _ => ⟨(), rfl⟩
       std_conj_unique := fun _ _ _ _ _ _ _ => rfl
       minFParabolic_exists := ⟨(), fun _ => rfl, fun _ _ _ => rfl⟩
       minFParabolic_conj := fun _ _ _ _ _ _ => ⟨(), rfl⟩ }, (), trivial, fun _ => rfl⟩
  obtain ⟨S₂, hS₂⟩ : ∃ S : ReductiveParabolicSystem, ¬ IsQuasiSplit S := by
    refine ⟨{
      geomG := ⟨Bool, false, fun a b => a != b, id, by decide, by decide, by decide, by decide,
        by decide⟩
      gal := ⟨Bool, false, fun a b => a != b, id, by decide, by decide, by decide, by decide,
        by decide⟩
      P := Option Bool
      le := fun x y => x = y ∨ y = none
      isBorel := fun x => x ≠ none
      top := none
      conj := ⟨fun g x => Option.map (fun c => g != c) x,
        by rintro (_ | (_ | _)) <;> rfl,
        by intro g h x; cases g <;> cases h <;> rcases x with _ | (_ | _) <;> rfl⟩
      galAct := ⟨fun g x => Option.map (fun c => g != c) x,
        by rintro (_ | (_ | _)) <;> rfl,
        by intro g h x; cases g <;> cases h <;> rcases x with _ | (_ | _) <;> rfl⟩
      le_refl := fun _ => Or.inl rfl
      le_antisymm := fun _ _ h h' =>
        Or.elim h id (fun hy => Or.elim h' Eq.symm (fun hx => hx.trans hy.symm))
      le_trans := by
        rintro _ _ _ (rfl | rfl) h2
        · exact h2
        · rcases h2 with rfl | rfl <;> exact Or.inr rfl
      le_top := fun _ => Or.inr rfl
      top_fixed := fun _ => rfl
      borel_exists := ⟨some true, fun h => by cases h⟩
      borel_minimal := fun _ _ hb h => Or.elim h id (fun e => (hb e).elim)
      borel_le_of_parabolic := by
        rintro (_ | c)
        · exact ⟨some true, (fun h => by cases h), Or.inr rfl⟩
        · exact ⟨some c, (fun h => by cases h), Or.inl rfl⟩
      borel_conj := by
        intro x₁ x₂ h₁ h₂
        rcases x₁ with _ | c₁
        · exact (h₁ rfl).elim
        · rcases x₂ with _ | c₂
          · exact (h₂ rfl).elim
          · exact ⟨c₁ != c₂, by cases c₁ <;> cases c₂ <;> rfl⟩
      isBorel_of_conj := by
        intro _ x hx
        rcases x with _ | _
        · exact (hx rfl).elim
        · intro h'
          cases h'
      isBorel_of_gal := by
        intro _ x hx
        rcases x with _ | _
        · exact (hx rfl).elim
        · intro h'
          cases h'
      gal_le := by
        rintro _ _ _ (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
      conj_le := by
        rintro _ _ _ (rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
      gal_conj_preserve := by
        rintro γ x _ ⟨g, rfl⟩
        refine ⟨g, ?_⟩
        cases γ <;> cases g <;> rcases x with _ | (_ | _) <;> rfl
      std_conj_unique := by
        rintro b _ _ hb hx hy ⟨_, hg⟩
        rcases b with _ | _
        · exact (hb rfl).elim
        · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · rfl
          · cases hg
          · cases hg
          · rfl
      minFParabolic_exists := ⟨none, fun _ => rfl, fun q hq _ => by
        rcases q with _ | c
        · rfl
        · have h := hq true
          cases c <;> cases h⟩
      minFParabolic_conj := by
        intro p₁ p₂ h₁ _ h₂ _
        refine ⟨false, ?_⟩
        rcases p₁ with _ | c₁
        · rcases p₂ with _ | c₂
          · rfl
          · have h := h₂ true
            cases c₂ <;> cases h
        · have h := h₁ true
          cases c₁ <;> cases h }, ?_⟩
    rintro ⟨b, hb, hf⟩
    rcases b with _ | c
    · exact hb rfl
    · have h := hf true
      cases c <;> cases h
  obtain ⟨D₁, hD₁⟩ : ∃ D : GoodReductionLocalData, D.sys = S₁ := by
    obtain ⟨b, hb, hbf⟩ := hS₁
    exact ⟨{ sys := S₁
             tits := titsOf S₁
             frobG := { grp := ⟨Unit, (), fun _ _ => (), fun _ => (), fun _ _ _ => rfl,
                          fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
                        frob := id
                        frob_one := rfl
                        frob_mul := fun _ _ => rfl }
             langSurj := fun _ => ⟨(), rfl⟩
             frobBorel := { Pt := Unit
                            act := ⟨fun _ x => x, fun _ => rfl, fun _ _ _ => rfl⟩
                            frobPt := id
                            nonempty := ⟨(), trivial⟩
                            transitive := fun _ _ => ⟨(), rfl⟩
                            frob_compat := fun _ _ => rfl }
             borelTower := { pts := fun _ => Unit
                             proj := fun _ x => x
                             liftStep := fun _ x => x
                             proj_liftStep := fun _ _ => rfl }
             specialFiberToTower := fun _ _ => ()
             integralToRationalBorel := fun _ => ⟨b, hb, hbf⟩ }, rfl⟩
  refine ⟨fun S T => ⟨(P1 S).1, (P1 S).2.1, form2 S T, (P1 S).2.2⟩,
    ⟨fun H => ⟨Iff.rfl, lang_fixed H⟩, tower, fun Place M v hv => ?_⟩,
    ⟨hensel, ⟨S₁, titsOf S₁, S₂, titsOf S₂, hS₁, hS₂⟩, ?_⟩⟩
  · have hq := global Place M v hv
    exact ⟨hq, (P1 _).1.mp hq, (form2 _ _).mp hq, (P1 _).2.2.mp hq⟩
  · refine ⟨{ badPlaces := [0, 1]
              localSys := fun v => if v ≤ 1 then S₂ else S₁
              localTits := fun _ => titsOf _
              goodData := fun v hv => ⟨D₁, by
                show D₁.sys = if v ≤ 1 then S₂ else S₁
                simp at hv
                rw [if_neg (show ¬ v ≤ 1 by omega), hD₁]⟩ }, rfl, ?_, ?_, ?_⟩
    · show ¬ IsQuasiSplit (if (0 : ℕ) ≤ 1 then S₂ else S₁)
      rw [if_pos (show (0 : ℕ) ≤ 1 by norm_num)]
      exact hS₂
    · show ¬ IsQuasiSplit (if (1 : ℕ) ≤ 1 then S₂ else S₁)
      rw [if_pos (show (1 : ℕ) ≤ 1 by norm_num)]
      exact hS₂
    · intro v h0 h1
      show IsQuasiSplit (if v ≤ 1 then S₂ else S₁)
      rw [if_neg (show ¬ v ≤ 1 by omega)]
      exact hS₁
