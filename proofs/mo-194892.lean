import OMAStatements.S_mo_194892
import Mathlib

/-!
Apply rigidity to the difference between the value on a product and the
value on its first factor. Properness supplies a neighborhood on which
the difference lands in an affine open. Trivial pushforward then makes
it independent of the first factor, and density extends the equality.
-/

open OMA.S_mo_194892 in
theorem OMA.solution : type_of% @OMA.S_mo_194892.main := by
  intro C E F f hf
  let X := E.grp.carrier
  let Y := F.grp.carrier
  let B := C.prod X X
  let l := C.fst X X
  let r := C.snd X X
  have pc {T U V W : C.Obj} (a : C.Hom U V) (b : C.Hom U W) (c : C.Hom T U) :
      C.comp (C.pair a b) c = C.pair (C.comp a c) (C.comp b c) := by
    apply C.pair_unique
    · rw [← C.comp_assoc, C.fst_pair, C.fst_pair]
    · rw [← C.comp_assoc, C.snd_pair, C.snd_pair]
  have bc {T U : C.Obj} (a : C.Hom T U) :
      C.comp (C.toBase U) a = C.toBase T := C.toBase_unique _ _
  let m (G : SGroupScheme C) {T : C.Obj} (a b : C.Hom T G.carrier) :=
    C.comp G.mul (C.pair a b)
  let e (G : SGroupScheme C) (T : C.Obj) := C.comp G.one (C.toBase T)
  have mc (G : SGroupScheme C) {T U : C.Obj} (a b : C.Hom U G.carrier) (c : C.Hom T U) :
      C.comp (m G a b) c = m G (C.comp a c) (C.comp b c) := by
    unfold m
    rw [C.comp_assoc, pc]
  have el (G : SGroupScheme C) {T : C.Obj} (a : C.Hom T G.carrier) :
      m G (e G T) a = a := by
    have h := congrArg (fun z => C.comp z a) G.one_mul
    simpa only [C.comp_assoc, pc, bc, C.id_comp] using h
  have er (G : SGroupScheme C) {T : C.Obj} (a : C.Hom T G.carrier) :
      m G a (e G T) = a := by
    have h := congrArg (fun z => C.comp z a) G.mul_one
    simpa only [C.comp_assoc, pc, bc, C.id_comp] using h
  have il (G : SGroupScheme C) {T : C.Obj} (a : C.Hom T G.carrier) :
      m G (C.comp G.inv a) a = e G T := by
    have h := congrArg (fun z => C.comp z a) G.mul_left_inv
    simpa only [C.comp_assoc, pc, bc, C.id_comp] using h
  have ir (G : SGroupScheme C) {T : C.Obj} (a : C.Hom T G.carrier) :
      m G a (C.comp G.inv a) = e G T := by
    have h := congrArg (fun z => C.comp z a) G.mul_right_inv
    simpa only [C.comp_assoc, pc, bc, C.id_comp] using h
  have ma (G : SGroupScheme C) {T : C.Obj} (a b c : C.Hom T G.carrier) :
      m G (m G a b) c = m G a (m G b c) := by
    have h := congrArg (fun z => C.comp z (C.pair (C.pair a b) c)) G.mul_assoc
    simpa only [prodMap, C.comp_assoc, pc, C.fst_pair, C.snd_pair, C.id_comp] using h
  have cancel (G : SGroupScheme C) {T : C.Obj} (a b : C.Hom T G.carrier) :
      m G a (m G (C.comp G.inv a) b) = b := by
    rw [← ma, ir, el]
  have fe (T : C.Obj) : C.comp f (e E.grp T) = e F.grp T := by
    unfold e
    rw [← C.comp_assoc, hf]
  let d := m F.grp (C.comp F.grp.inv (C.comp f l)) (C.comp f (m E.grp l r))
  have dm {T : C.Obj} (a b : C.Hom T X) :
      C.comp d (C.pair a b) =
        m F.grp (C.comp F.grp.inv (C.comp f a)) (C.comp f (m E.grp a b)) := by
    unfold d l r
    rw [mc, C.comp_assoc, C.comp_assoc, C.fst_pair, C.comp_assoc, mc,
      C.fst_pair, C.snd_pair]
  have dr : C.comp d (C.pair (C.id X) (e E.grp X)) = e F.grp X := by
    rw [dm, er, il]
  have dl {T : C.Obj} (b : C.Hom T X) : C.comp d (C.pair (e E.grp T) b) = C.comp f b := by
    rw [dm, el, fe]
    have hi : C.comp F.grp.inv (e F.grp T) = e F.grp T :=
      (er F.grp _).symm.trans (il F.grp _)
    rw [hi, el]
  have rigid : d = C.comp f r := by
    apply C.zariski_local
    intro p
    let s := C.mapPt (C.toBase B) p
    obtain ⟨U, hU, hu, aff⟩ := C.exists_affine_open Y (C.mapPt F.grp.one s)
    let V := fun y : C.Pt X => ∀ q : C.Pt B, C.mapPt r q = y → U (C.mapPt d q)
    have hV : C.IsOpen X V := E.proper X _ (C.isOpen_preimage d hU)
    let W := fun t => V (C.mapPt E.grp.one t)
    have hW : C.IsOpen C.base W := C.isOpen_preimage E.grp.one hV
    have hs : W s := by
      intro q hq
      have h := C.prod_section_fiber E.grp.one q s hq
      have hb : C.mapPt (C.toBase X) (C.mapPt l q) = s := by
        rw [← C.mapPt_comp, C.toBase_unique (C.comp (C.toBase X) l) (C.comp (C.toBase X) r),
          C.mapPt_comp, hq, ← C.mapPt_comp,
          C.toBase_unique (C.comp (C.toBase X) E.grp.one) (C.id C.base), C.mapPt_id]
      change q = C.mapPt (C.pair (C.id X) (e E.grp X)) (C.mapPt l q) at h
      rw [h, ← C.mapPt_comp, dr]
      unfold e
      rw [C.mapPt_comp, hb]
      exact hu
    refine ⟨_, C.isOpen_preimage (C.toBase B) hW, hs, ?_⟩
    apply C.flat_geom_integral_dense E.flat_geom_integral E.flat_geom_integral F.separated
      W hW V hV
    · intro t ht
      refine ⟨C.mapPt E.grp.one t, ?_, ht⟩
      rw [← C.mapPt_comp, C.toBase_unique (C.comp (C.toBase X) E.grp.one) (C.id C.base), C.mapPt_id]
    let A := C.openObj X V hV
    let i := C.openIncl X V hV
    let j := C.pair (C.fst X A) (C.comp i (C.snd X A))
    obtain ⟨g, hg⟩ := C.open_factor U hU (C.comp d j) (by
      intro q
      rw [C.mapPt_comp]
      apply C.openIncl_mem X V hV (C.mapPt (C.snd X A) q) (C.mapPt j q)
      unfold j r
      rw [← C.mapPt_comp, C.snd_pair, C.mapPt_comp])
    obtain ⟨ψ, _, hψ⟩ := E.trivial_pushforward A
    obtain ⟨k, hk, _⟩ := C.affine_spec aff A (RingMap.comp ψ (C.pullSec g))
    have hgk : g = C.comp k (C.snd X A) := by
      obtain ⟨z, _, hz⟩ := C.affine_spec aff _ (C.pullSec g)
      refine (hz g rfl).trans (hz _ ?_).symm
      rw [C.pullSec_comp, hk]
      change RingMap.comp (RingMap.comp (C.pullSec (C.snd X A)) ψ) (C.pullSec g) = _
      rw [hψ]
      rfl
    let O := fun q : C.Pt B => V (C.mapPt r q) ∧ W (C.mapPt (C.toBase B) q)
    have ho : C.IsOpen B O := C.isOpen_inter (C.isOpen_preimage r hV)
      (C.isOpen_preimage (C.toBase B) hW)
    let T := C.openObj B O ho
    let u := C.openIncl B O ho
    obtain ⟨v, hv⟩ := C.open_factor V hV (C.comp r u) (by
      intro t
      rw [C.mapPt_comp]
      exact (C.openIncl_mem B O ho t).1)
    have eq (a : C.Hom T X) : C.comp d (C.pair a (C.comp r u)) =
        C.comp (C.openIncl Y U hU) (C.comp k v) := by
      rw [← hv]
      have hj : C.comp j (C.pair a v) = C.pair a (C.comp i v) := by
        unfold j
        rw [pc, C.fst_pair, C.comp_assoc, C.snd_pair]
      rw [← hj, ← C.comp_assoc, ← hg, hgk, C.comp_assoc, C.comp_assoc, C.snd_pair]
    have hpair : C.pair (C.comp l u) (C.comp r u) = u := by
      apply C.pair_unique
      · rw [C.fst_pair]
      · rw [C.snd_pair]
    have he := (eq (C.comp l u)).trans (eq (e E.grp T)).symm
    rw [hpair, dl, ← C.comp_assoc] at he
    exact he
  have fm {T : C.Obj} (a b : C.Hom T X) :
      C.comp f (m E.grp a b) = m F.grp (C.comp f a) (C.comp f b) := by
    have h := dm a b
    rw [rigid, C.comp_assoc, C.snd_pair] at h
    rw [h, cancel]
  have fi : C.comp f E.grp.inv = C.comp F.grp.inv f := by
    have h := fm (C.id X) E.grp.inv
    change C.comp f (C.comp E.grp.mul _) = _ at h
    rw [E.grp.mul_right_inv, C.comp_id] at h
    change C.comp f (e E.grp X) = _ at h
    rw [fe] at h
    calc
      _ = m F.grp (e F.grp X) (C.comp f E.grp.inv) := (el _ _).symm
      _ = _ := by rw [← il F.grp f, ma, ← h, er]
  have ker (P : C.Hom C.base X) (T : C.Obj) (x : C.Hom T X) :
      preimageSubfunctor C f (sectionSubfunctor C (C.comp f P)) T x ↔
        translatedKernelSubfunctor C E.grp F.grp f P T x := by
    change C.comp f x = C.comp (C.comp f P) (C.toBase T) ↔
      C.comp f (C.comp (m E.grp (C.comp (C.comp E.grp.inv P) (C.toBase X)) (C.id X)) x) =
        e F.grp T
    rw [mc, C.id_comp, C.comp_assoc (C.comp E.grp.inv P), bc, fm,
      ← C.comp_assoc f, ← C.comp_assoc f, fi, C.comp_assoc F.grp.inv,
      C.comp_assoc F.grp.inv]
    constructor
    · intro h
      rw [h, il]
    · intro h
      exact (cancel F.grp (C.comp (C.comp f P) (C.toBase T)) (C.comp f x)).symm.trans
        ((congrArg (m F.grp (C.comp (C.comp f P) (C.toBase T))) h).trans (er _ _))
  refine ⟨?_, fi, ?_, ker, ?_⟩
  · have h := fm l r
    have hp : C.pair l r = C.id B := by
      apply C.pair_unique
      · rw [C.fst_pair, C.comp_id]
      · rw [C.snd_pair, C.comp_id]
    unfold m at h
    rw [hp, C.comp_id] at h
    exact h
  · intro P
    change C.comp f (m E.grp (C.comp P (C.toBase X)) (C.id X)) =
      C.comp (m F.grp (C.comp (C.comp f P) (C.toBase Y)) (C.id Y)) f
    rw [fm, mc, C.id_comp, C.comp_id, C.comp_assoc (C.comp f P), bc, C.comp_assoc]
  · intro I P
    rw [I.pull_divIdeal]
    exact congrArg I.divIdeal (funext fun T => funext fun x => propext (ker P T x))

