import OMAStatements.S_mo_340242
import Mathlib

/-!
An equivariant map to generic sections is injective by freeness. Lift locally
using a trivializing cover and Weil extension, then glue by uniqueness.
The identity generic map gives the section extension as a special case.
-/

open OMA.S_mo_340242 in
theorem OMA.solution : type_of% @OMA.S_mo_340242.main := by
  have lift {E : EtSiteData} {G : AbelianSchemeData E} {T S : EtaleGTorsor G}
      (φ : GenericTorsorMor T S) (V : E.Obj) (y : S.GenSect V) :
      ∃ x : T.Sect V, φ.map (T.toGen x) = y ∧
        ∀ z : T.Sect V, φ.map (T.toGen z) = y → z = x := by
    have inj {W : E.Obj} (x z : T.Sect W)
        (e : φ.map (T.toGen x) = φ.map (T.toGen z)) : x = z := by
      obtain ⟨a, rfl⟩ := T.act_surj x z
      rw [T.toGen_act, φ.map_act] at e
      have ha := S.genAct_inj _ (e.symm.trans (S.genAct_one _).symm)
      rw [G.toGen_inj (ha.trans G.toGen_one.symm), T.act_one]
    obtain ⟨U, u, hu, ⟨s⟩⟩ := T.etale_nonempty
    obtain ⟨P, p, q, _, hq⟩ := E.etale_pullback u (E.toBase V) hu
    obtain ⟨b, hb⟩ := S.genAct_surj (φ.map (T.toGen (T.res p s))) (S.genRes q y)
    obtain ⟨a, rfl⟩ := G.weil_ext b
    let t := T.act (T.res p s) a
    have ht : φ.map (T.toGen t) = S.genRes q y := by
      unfold t
      rw [T.toGen_act, φ.map_act, hb]
    have compat {W : E.Obj} (f g : E.Hom W P) (h : E.comp f q = E.comp g q) :
        T.res f t = T.res g t := by
      apply inj
      rw [← T.toGen_nat, ← T.toGen_nat, φ.map_nat, φ.map_nat, ht,
        S.genRes_comp, S.genRes_comp, h]
    obtain ⟨x, hx⟩ := T.sheaf_glue q t hq compat
    obtain ⟨c, hc⟩ := S.genAct_surj (φ.map (T.toGen x)) y
    obtain ⟨d, rfl⟩ := G.weil_ext c
    have hd := congrArg (S.genRes q) hc
    rw [S.genAct_nat, ← φ.map_nat, T.toGen_nat, hx, ht, G.toGen_nat] at hd
    have h1 := S.genAct_inj _ (hd.trans (S.genAct_one _).symm)
    have h2 := G.toGen_inj (h1.trans G.toGen_one.symm)
    have h3 := G.res_etale_inj q hq (h2.trans (G.res_one q).symm)
    rw [h3, G.toGen_one, S.genAct_one] at hc
    exact ⟨x, hc, fun z hz => inj z x (hz.trans hc.symm)⟩
  have extend {E : EtSiteData} {G : AbelianSchemeData E} (T : EtaleGTorsor G)
      (V : E.Obj) (y : T.GenSect V) :
      ∃ x : T.Sect V, T.toGen x = y ∧ ∀ z : T.Sect V, T.toGen z = y → z = x :=
    lift (T := T) (S := T) ⟨fun x => x, by intros; rfl, by intros; rfl⟩ V y
  refine ⟨?_, ?_, ?_⟩
  · intro E G T
    refine ⟨?_, extend T, fun ⟨x⟩ => ⟨T.toGen x⟩, ?_⟩
    · intro V x z h
      obtain ⟨_, _, hu⟩ := extend T V (T.toGen z)
      exact (hu x h).trans (hu z rfl).symm
    · rintro ⟨y⟩
      exact ⟨(extend T _ y).choose⟩
  · intro E G T S φ
    refine ⟨fun V x => extend S V (φ.map (T.toGen x)), ?_, ?_, ?_⟩
    · intro V y
      obtain ⟨x, hx, hu⟩ := lift φ V (S.toGen y)
      exact ⟨x, hx.symm, fun z hz => hu z hz.symm⟩
    · intro U V f x y h
      rw [← S.toGen_nat, ← T.toGen_nat, φ.map_nat, h]
    · intro V x y a h
      rw [S.toGen_act, T.toGen_act, φ.map_act, h]
  · intro A a ha
    refine ⟨⟨fun _ => A.one⟩, ?_⟩
    rintro ⟨f, hf, he⟩
    have h := congrArg (A.mul (A.inv (f false))) ((hf false true).trans he)
    rw [← A.mul_assoc, A.inv_mul, A.one_mul] at h
    exact ha h.symm
