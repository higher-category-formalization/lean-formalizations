module

import all LeanFormalizations.Quasicategories.TwistedArrowCenteredBoundary
import all LeanFormalizations.Quasicategories.TwistedArrowMappingSpace
import all LeanFormalizations.Quasicategories.TwistedArrowHorn
import all LeanFormalizations.Quasicategories.TwistedArrowCenteredFaces

/-!
# Gluing a centered boundary

For either restriction the prescribed simplex, the constant suffix and the
doubled boundary faces cover the extension domain. On overlaps containing
no source vertex all computations take place in the constant suffix.
-/

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.TwistedArrowCenteredBoundary

open SSet AugmentedSimplexCategory
open TwistedArrowHorn (simplex_mono_with_range simplex_factors_through_mono
  simplex_range_comp_subset)

noncomputable section

private inductive Piece (s : Side) (n : ℕ) (d : SimplexCategory) : Type u
  | side (a : d ⟶ s.ordinal.obj ⦋n⦌)
  | target (a : d ⟶ prefixPointReversedOrdinal.obj ⦋n⦌)
  | face {e : SimplexCategory} (f : e ⟶ ⦋n⦌) (hm : Mono f)
      (hf : stdSimplex.objEquiv.symm f ∈ (SSet.boundary.{u} n).obj (op e))
      (a : d ⟶ centeredTwistedOrdinal.obj e)

variable {n : ℕ} {d e : SimplexCategory} {s : Side}

private def Piece.simplex : Piece.{u} s n d → (d ⟶ centeredTwistedOrdinal.obj ⦋n⦌)
  | .side a => a ≫ s.inc.app ⦋n⦌
  | .target a => a ≫ includeCenteredTargetOrdinal.app ⦋n⦌
  | .face f _ _ a => a ≫ centeredTwistedOrdinal.map f

private theorem inBoundary (f : e ⟶ ⦋n⦌) :
    stdSimplex.objEquiv.symm f ∈ (SSet.boundary.{u} n).obj (op e) ↔
      ∃ i, i ∉ Set.range f.toOrderHom := by
  cases e
  exact mem_boundary_iff_notMem_range _

private theorem Piece.mem (c : Piece.{u} s n d) :
    stdSimplex.objEquiv.symm c.simplex ∈ (s.domain.{u} n).obj (op d) := by
  rw [s.mem_domain]
  cases c with
  | side a =>
    exact Or.inl fun j ↦ (s.inc_range ⦋n⦌ _).1 ⟨a.toOrderHom j, rfl⟩
  | target a =>
    exact Or.inr (.inl fun j ↦ (target_range ⦋n⦌ _).1 ⟨a.toOrderHom j, rfl⟩)
  | face f _ hf a =>
    obtain ⟨i, hi⟩ := (inBoundary f).1 hf
    have h := simplex_range_comp_subset a (centeredTwistedOrdinal.map f)
    exact Or.inr (.inr ⟨i, fun hl ↦ hi ((range_left f i).1 (h hl)),
      fun hr ↦ hi ((range_right f i).1 (h hr))⟩)

private theorem exists_piece (a : d ⟶ centeredTwistedOrdinal.obj ⦋n⦌)
    (ha : stdSimplex.objEquiv.symm a ∈ (s.domain.{u} n).obj (op d)) :
    ∃ c : Piece.{u} s n d, c.simplex = a := by
  rw [s.mem_domain] at ha
  rcases ha with h | h | ⟨i, hl, hr⟩
  · let : Mono (s.inc.app ⦋n⦌) := s.inc_mono _
    obtain ⟨b, hb⟩ := simplex_factors_through_mono a (s.inc.app ⦋n⦌) (by
      rintro _ ⟨j, rfl⟩
      exact (s.inc_range _ _).2 (h j))
    exact ⟨.side b, hb⟩
  · let : Mono (includeCenteredTargetOrdinal.app ⦋n⦌) := target_mono _
    obtain ⟨b, hb⟩ := simplex_factors_through_mono a (includeCenteredTargetOrdinal.app ⦋n⦌) (by
      rintro _ ⟨j, rfl⟩
      exact (target_range _ _).2 (h j))
    exact ⟨.target b, hb⟩
  · let S := Finset.univ.erase i
    by_cases hn : S.Nonempty
    · obtain ⟨k, f, hm, hS⟩ := simplex_mono_with_range (d := ⦋n⦌) S hn
      have hf := (inBoundary.{u} f).2 ⟨i, by rw [hS]; exact Finset.notMem_erase _ _⟩
      let : Mono (centeredTwistedOrdinal.map f) := centeredMono f
      obtain ⟨b, hb⟩ := simplex_factors_through_mono a (centeredTwistedOrdinal.map f) (by
        intro z hz
        rcases splitVertex (n := n) z with ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
        · rw [range_left, hS]
          exact Finset.mem_erase.2 ⟨by rintro rfl; exact hl hz, Finset.mem_univ _⟩
        · exact ⟨middle k.len, map_middle f⟩
        · rw [range_right, hS]
          exact Finset.mem_erase.2 ⟨by rintro rfl; exact hr hz, Finset.mem_univ _⟩)
      exact ⟨.face f hm hf b, hb⟩
    · obtain ⟨b, hb⟩ := suffix_factor a (by
        rintro ⟨j, hj⟩
        apply hn
        exact ⟨j, Finset.mem_erase.2 ⟨by rintro rfl; exact hl hj, Finset.mem_univ _⟩⟩)
      exact ⟨.target b, hb⟩

private def Piece.precomp (k : d ⟶ e) : Piece.{u} s n e → Piece.{u} s n d
  | .side a => .side (k ≫ a)
  | .target a => .target (k ≫ a)
  | .face f hm hf a => .face f hm hf (k ≫ a)

private theorem Piece.precomp_simplex (k : d ⟶ e) (c : Piece.{u} s n e) :
    (c.precomp k).simplex = k ≫ c.simplex := by
  cases c <;> exact Category.assoc _ _ _

variable {X : SSet.{u}} {y : X _⦋0⦌}

private abbrev bdValue (b : (SSet.boundary.{u} n : SSet.{u}) ⟶ (centeredFixedTarget y : SSet.{u}))
    (f : e ⟶ ⦋n⦌) (hf : stdSimplex.objEquiv.symm f ∈ (SSet.boundary.{u} n).obj (op e)) :
    X.obj (op (centeredTwistedOrdinal.obj e)) :=
  (b.app _ ⟨stdSimplex.objEquiv.symm f, hf⟩).val

private theorem bdValue_precomp
    (b : (SSet.boundary.{u} n : SSet.{u}) ⟶ (centeredFixedTarget y : SSet.{u}))
    (a : d ⟶ e) (f : e ⟶ ⦋n⦌)
    (hf : stdSimplex.objEquiv.symm f ∈ (SSet.boundary.{u} n).obj (op e)) :
    bdValue b (a ≫ f) ((SSet.boundary n).map a.op hf) =
      X.map (centeredTwistedOrdinal.map a).op (bdValue b f hf) :=
  congrArg Subtype.val (NatTrans.naturality_apply b a.op ⟨stdSimplex.objEquiv.symm f, hf⟩)

private structure Data (s : Side) (n : ℕ) {X : SSet.{u}} (y : X _⦋0⦌) where
  bd : (SSet.boundary.{u} n : SSet.{u}) ⟶ (centeredFixedTarget y : SSet.{u})
  top : X.obj (op (s.ordinal.obj ⦋n⦌))
  side {e : SimplexCategory} (f : e ⟶ ⦋n⦌)
    (hf : stdSimplex.objEquiv.symm f ∈ (SSet.boundary.{u} n).obj (op e)) :
    X.map (s.inc.app e).op (bdValue bd f hf) = X.map (s.ordinal.map f).op top
  suffix {d : SimplexCategory} (a : d ⟶ s.ordinal.obj ⦋n⦌)
    (h : ¬ ∃ i, left i ∈ Set.range (a ≫ s.inc.app ⦋n⦌).toOrderHom) :
    X.map a.op top = constantOrdinalSimplex y d

private def Piece.value (D : Data s n y) : Piece.{u} s n d → X.obj (op d)
  | .side a => X.map a.op D.top
  | .target _ => constantOrdinalSimplex y d
  | .face f _ hf a => X.map a.op (bdValue D.bd f hf)

private theorem Piece.precomp_value (D : Data s n y) (k : d ⟶ e) (c : Piece.{u} s n e) :
    (c.precomp k).value D = X.map k.op (c.value D) := by
  cases c <;> simp [Piece.precomp, Piece.value, op_comp, Functor.map_comp,
    map_constantOrdinalSimplex]

private theorem target_noLeft (a : d ⟶ prefixPointReversedOrdinal.obj ⦋n⦌) :
    ¬ ∃ i, left i ∈ Set.range (a ≫ includeCenteredTargetOrdinal.app ⦋n⦌).toOrderHom := by
  rintro ⟨i, hi⟩
  have h := simplex_range_comp_subset a _ hi
  exact (not_le_of_gt (left_lt_middle i)) ((target_range ⦋n⦌ _).1 h)

private theorem Piece.constant (D : Data s n y) (c : Piece.{u} s n d)
    (h : ¬ ∃ i, left i ∈ Set.range c.simplex.toOrderHom) :
    c.value D = constantOrdinalSimplex y d := by
  cases c with
  | side a => exact D.suffix a h
  | target => rfl
  | @face e f _ hf a =>
    obtain ⟨r, rfl⟩ := suffix_factor a (noLeft_of_comp f a h)
    have hb : X.map (includeCenteredTargetOrdinal.app e).op (bdValue D.bd f hf) =
        constantOrdinalSimplex y (prefixPointReversedOrdinal.obj e) :=
      (D.bd.app _ ⟨stdSimplex.objEquiv.symm f, hf⟩).property
    rw [value, ← map_ordinal_comp_apply, hb, map_constantOrdinalSimplex]

private theorem side_face (D : Data s n y) (f : e ⟶ ⦋n⦌)
    (hf : stdSimplex.objEquiv.symm f ∈ (SSet.boundary.{u} n).obj (op e))
    (a : d ⟶ centeredTwistedOrdinal.obj e) (b : d ⟶ s.ordinal.obj ⦋n⦌)
    (h : a ≫ centeredTwistedOrdinal.map f = b ≫ s.inc.app ⦋n⦌) :
    X.map a.op (bdValue D.bd f hf) = X.map b.op D.top := by
  obtain ⟨c, rfl, rfl⟩ := s.factor _ _ _ h
  rw [← map_ordinal_comp_apply, D.side, map_ordinal_comp_apply]

private theorem Piece.compatible (D : Data s n y) (c c' : Piece.{u} s n d)
    (h : c.simplex = c'.simplex) : c.value D = c'.value D := by
  by_cases hl : ∃ i, left i ∈ Set.range c.simplex.toOrderHom
  · have hl' := hl
    rw [h] at hl'
    cases c with
    | target a => exact (target_noLeft a hl).elim
    | side a =>
      cases c' with
      | target b => exact (target_noLeft b hl').elim
      | side b =>
        let : Mono (s.inc.app ⦋n⦌) := s.inc_mono _
        have hab : a = b := (cancel_mono (s.inc.app ⦋n⦌)).1 h
        rw [hab]
      | face f _ hf b => exact (side_face D f hf b a h.symm).symm
    | face f hm hf a =>
      cases c' with
      | target b => exact (target_noLeft b hl').elim
      | side b => exact side_face D f hf a b h
      | face g hg hh b =>
        obtain ⟨k, p, q, r, he, rfl, rfl⟩ := commonFactor f g a b h hl
        rw [value, value, ← map_ordinal_comp_apply, ← map_ordinal_comp_apply,
          ← bdValue_precomp D.bd p f hf, ← bdValue_precomp D.bd q g hh]
        congr 1
        exact congrArg (fun z ↦ (D.bd.app (op k) z).val)
          (Subtype.ext (congrArg stdSimplex.objEquiv.symm he))
  · have hl' := hl
    rw [h] at hl'
    exact (c.constant D hl).trans (c'.constant D hl').symm

private def pieceOf (a : (s.domain.{u} n : SSet.{u}).obj (op d)) : Piece.{u} s n d :=
  Classical.choose (exists_piece (s := s) (n := n) (stdSimplex.objEquiv a.val)
    (by simpa only [Equiv.symm_apply_apply] using a.property))

private theorem pieceOf_simplex (a : (s.domain.{u} n : SSet.{u}).obj (op d)) :
    (pieceOf (s := s) (n := n) a).simplex = stdSimplex.objEquiv a.val :=
  Classical.choose_spec (exists_piece (s := s) (n := n) (stdSimplex.objEquiv a.val)
    (by simpa only [Equiv.symm_apply_apply] using a.property))

private def Data.glued (D : Data s n y) : (s.domain.{u} n : SSet.{u}) ⟶ X where
  app d := ↾fun a ↦ (pieceOf (s := s) (n := n) a).value D
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro a
    let a' := (s.domain n : SSet.{u}).map f a
    let c := pieceOf (s := s) (n := n) a
    let c' := pieceOf (s := s) (n := n) a'
    change c'.value D = X.map f (c.value D)
    refine (Piece.compatible D c' (c.precomp f.unop) ?_).trans (c.precomp_value D _)
    dsimp only [c, c']
    rw [Piece.precomp_simplex, pieceOf_simplex, pieceOf_simplex]
    apply stdSimplex.objEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    change (stdSimplex.obj (centeredTwistedOrdinal.obj ⦋n⦌)).map f a.val = _
    rw [← stdSimplex.map_objEquiv_symm, Equiv.symm_apply_apply]
    rfl

private theorem Data.glued_value (D : Data s n y) (c : Piece.{u} s n d) :
    D.glued.app (op d) ⟨stdSimplex.objEquiv.symm c.simplex, c.mem⟩ = c.value D := by
  apply Piece.compatible D
  rw [pieceOf_simplex, Equiv.apply_symm_apply]

open CategoryTheory.Limits

private theorem Data.arm (D : Data .twisted n y) :
    Subcomplex.homOfLE (rightArm_le_twistedDomain n) ≫ D.glued = SSet.const y := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro v
  let a : k.unop ⟶ centeredTwistedOrdinal.obj ⦋n⦌ := stdSimplex.objEquiv v.val
  let : Mono (includeCenteredTargetOrdinal.app ⦋n⦌) := target_mono _
  obtain ⟨b, hb⟩ := simplex_factors_through_mono a (includeCenteredTargetOrdinal.app ⦋n⦌) (by
    rintro _ ⟨j, rfl⟩
    apply (target_range _ _).2
    have hv := (stdSimplex.mem_face_iff (rightArm n) v.val).1 v.property j
    exact (Finset.mem_filter.1 hv).2)
  let c : Piece.{u} .twisted n k.unop := .target b
  have h : (Subcomplex.homOfLE (rightArm_le_twistedDomain n)).app k v =
      (⟨stdSimplex.objEquiv.symm c.simplex, c.mem⟩ : (Side.twisted.domain n : SSet.{u}).obj k) := by
    apply Subtype.ext
    change v.val = stdSimplex.objEquiv.symm (b ≫ _)
    rw [hb]
    exact (Equiv.symm_apply_apply _ _).symm
  exact (congrArg (D.glued.app k) h).trans (D.glued_value c)

private theorem Data.extension [X.Quasicategory] (D : Data s n y) :
    ∃ w : (Δ[n + 1 + n + 1] : SSet.{u}) ⟶ X, (s.domain n).ι ≫ w = D.glued := by
  cases s with
  | twisted => exact exists_extension_twistedDomain y D.glued D.arm
  | slice =>
    let : SSet.InnerFibration (terminal.from X) :=
      (SSet.quasicategory_iff_innerFibration X).1 inferInstance
    have lift := innerAnodyne_sliceDomain n (terminal.from X) (SSet.mem_innerFibrations _)
    have sq : CommSq D.glued (sliceDomain n).ι (terminal.from X) (terminal.from _) :=
      ⟨terminal.hom_ext _ _⟩
    obtain ⟨l⟩ := (lift.sq_hasLift sq).exists_lift
    exact ⟨l.l, l.fac_left⟩

private theorem Data.exists_simplex [X.Quasicategory] (D : Data s n y) :
    ∃ z : X.obj (op (centeredTwistedOrdinal.obj ⦋n⦌)),
      ∀ {d : SimplexCategory} (c : Piece.{u} s n d), X.map c.simplex.op z = c.value D := by
  obtain ⟨w, hw⟩ := D.extension
  refine ⟨SSet.yonedaEquiv w, fun c ↦ ?_⟩
  have hc := ConcreteCategory.congr_hom (NatTrans.congr_app hw (op _))
    ⟨stdSimplex.objEquiv.symm c.simplex, c.mem⟩
  rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  exact hc.trans (D.glued_value c)

private theorem Data.filler [X.Quasicategory] (D : Data s n y) :
    ∃ z : (centeredFixedTarget y : SSet.{u}) _⦋n⦌,
      X.map (s.inc.app ⦋n⦌).op z.val = D.top ∧
      (SSet.boundary n).ι ≫ SSet.yonedaEquiv.symm z = D.bd := by
  classical
  obtain ⟨a, ha⟩ := D.exists_simplex
  have ht := ha (.target (𝟙 _))
  simp only [Piece.simplex, Piece.value, Category.id_comp] at ht
  let z : (centeredFixedTarget y : SSet.{u}) _⦋n⦌ := ⟨a, ht⟩
  refine ⟨z, ?_, ?_⟩
  · have hs := ha (.side (𝟙 _))
    simp only [Piece.simplex, Piece.value, Category.id_comp, op_id, X.map_id,
      ConcreteCategory.id_apply] at hs
    exact hs
  · apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro v
    obtain ⟨v, hv⟩ := v
    obtain ⟨f, rfl⟩ := (stdSimplex.objEquiv.symm.surjective v)
    apply Subtype.ext
    change ((SSet.yonedaEquiv.symm z).app k (stdSimplex.objEquiv.symm f)).val =
      bdValue D.bd f hv
    rw [SSet.yonedaEquiv_symm_app_objEquiv_symm]
    change X.map (centeredTwistedOrdinal.map f).op a = _
    let S := Finset.univ.filter (fun i ↦ i ∈ Set.range f.toOrderHom)
    have hS : S.Nonempty := ⟨f.toOrderHom 0, Finset.mem_filter.2
      ⟨Finset.mem_univ _, Set.mem_range_self _⟩⟩
    obtain ⟨e, g, hm, hg⟩ := simplex_mono_with_range (d := ⦋n⦌) S hS
    have hr : Set.range g.toOrderHom = Set.range f.toOrderHom := by
      rw [hg]
      ext
      simp [S]
    have hb := (inBoundary.{u} g).2 (hr.symm ▸ (inBoundary f).1 hv)
    obtain ⟨p, rfl⟩ := simplex_factors_through_mono f g hr.ge
    have he := ha (.face g hm hb (centeredTwistedOrdinal.map p))
    rw [centeredTwistedOrdinal.map_comp]
    exact he.trans (bdValue_precomp D.bd p g hb).symm

end

end LeanFormalizations.Quasicategories.TwistedArrowCenteredBoundary
