module

public import LeanFormalizations.Quasicategories.RightFibrationCategory
public import LeanFormalizations.Quasicategories.SimplicialSliceExponentials
public import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase
public import LeanFormalizations.Quasicategories.CofinalComposition
import all LeanFormalizations.Quasicategories.CofinalComposition
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Mapping spaces under simultaneous change of base

In the last square in the [proof of HTT Proposition 2.2.3.11](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L660-L686),
restricting both objects to a pushout of bases gives a strict pullback of mapping spaces.
Strict gluing uses no fibrancy; right fibrancy of the target makes restriction against a
monomorphism a Kan fibration. For the displayed cofibration `X ⟶ Y` this is the restriction
from `Y` to `X`, not the bottom arrow labelled `g` in the cited diagram. The square concerns
unlocalized slice homs.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite HomotopicalAlgebra MorphismProperty
open CartesianMonoidalCategory (fst)
open scoped SSet.modelCategoryQuillen

universe u v w

namespace LeanFormalizations.Quasicategories

noncomputable section

attribute [local instance] Over.cartesianMonoidalCategory Over.braidedCategory
  simplicialSliceMonoidalClosed

variable {S : SSet.{u}} (P Q : Over S)

/-- At the original base, only the shape varies by product in the slice. -/
abbrev baseChangeShapeDiagram := (tensorLeft P).op ⋙ sectionSpaceFunctor Q.hom

/-- The coefficient base-change isomorphism at a test object. -/
def baseChangeSectionIso (T : Over S) :
    (baseChangeShapeDiagram P Q).obj (op T) ≅ sectionSpace (pullback.snd Q.hom T.hom)
      (pullback.snd P.hom T.hom) := by
  let e := asIso (sectionSpaceBaseChange Q.hom T.hom (pullback.snd P.hom T.hom)
    (pullback.fst P.hom T.hom ≫ P.hom) pullback.condition.symm)
  exact e

/-- Simultaneously pull back source and target to the varying simplicial base. -/
def baseChangeMappingSpaces : (Over S)ᵒᵖ ⥤ SSet.{u} where
  obj T := sectionSpace (pullback.snd Q.hom T.unop.hom) (pullback.snd P.hom T.unop.hom)
  map {U T} k := (baseChangeSectionIso P Q U.unop).inv ≫ (baseChangeShapeDiagram P Q).map k ≫
    (baseChangeSectionIso P Q T.unop).hom
  map_id _ := by simp
  map_comp f g := by simp

/-- The fixed-base description is natural in the test object. -/
def baseChangeSectionNatIso : baseChangeShapeDiagram P Q ≅ baseChangeMappingSpaces P Q :=
  NatIso.ofComponents (fun T ↦ baseChangeSectionIso P Q T.unop) (by
    intro U T k
    change _ = _ ≫ (baseChangeSectionIso P Q U.unop).inv ≫ _ ≫ _
    simp)

/-- The comparison lifts a family to the pullback without changing its original target
coordinate. The other coordinate is prescribed by the section equation. -/
theorem baseChangeSectionIso_hom_fst (T : Over S) {K : SSet.{u}}
    (h : K ⟶ (baseChangeShapeDiagram P Q).obj (op T)) :
    (sectionSpaceHomEquiv _ _ K (h ≫ (baseChangeSectionIso P Q T).hom)).val ≫
      pullback.fst Q.hom T.hom = (sectionSpaceHomEquiv Q.hom (P ⊗ T).hom K h).val := by
  change (sectionSpaceHomEquiv _ _ K (h ≫ sectionSpaceBaseChange Q.hom T.hom
    (pullback.snd P.hom T.hom) (P ⊗ T).hom pullback.condition.symm)).val ≫ _ = _
  erw [sectionSpaceBaseChange_val, pullback.lift_fst]
  rfl

/-- Projecting a restricted family to the original target precomposes it by the induced
map of pulled-back sources, without changing the simplicial parameter. -/
theorem baseChangeMappingSpaces_map_fst {T U : Over S} (k : T ⟶ U) {K : SSet.{u}}
    (h : K ⟶ (baseChangeMappingSpaces P Q).obj (op U)) :
    (sectionSpaceHomEquiv _ _ K (h ≫ (baseChangeMappingSpaces P Q).map k.op)).val ≫
      pullback.fst Q.hom T.hom = (P ◁ k).left ▷ K ≫
        (sectionSpaceHomEquiv _ _ K h).val ≫ pullback.fst Q.hom U.hom := by
  change (sectionSpaceHomEquiv _ _ K (h ≫ _ ≫ _ ≫ (baseChangeSectionIso P Q T).hom)).val ≫ _ = _
  erw [← Category.assoc, ← Category.assoc, baseChangeSectionIso_hom_fst,
    sectionSpaceHomEquiv_comp_map Q.hom (P ◁ k),
    ← baseChangeSectionIso_hom_fst P Q U (h ≫ (baseChangeSectionIso P Q U).inv)]
  erw [Category.assoc h, Iso.inv_hom_id, Category.comp_id]

/-- The second coordinate is the *new* base point of the source, independent of the parameter. -/
theorem baseChangeMappingSpaces_map_snd {T U : Over S} (k : T ⟶ U) {K : SSet.{u}}
    (h : K ⟶ (baseChangeMappingSpaces P Q).obj (op U)) :
    (sectionSpaceHomEquiv _ _ K (h ≫ (baseChangeMappingSpaces P Q).map k.op)).val ≫
      pullback.snd Q.hom T.hom = fst (pullback P.hom T.hom) K ≫ pullback.snd P.hom T.hom :=
  (sectionSpaceHomEquiv _ _ K _).property

/-- Every colimit of bases gives a limit of the actual mapping spaces. -/
def isLimit_baseChangeMappingSpaces {J : Type v} [Category.{w} J] {D : J ⥤ Over S}
    {c : Cocone D} (hc : IsColimit c) : IsLimit ((baseChangeMappingSpaces P Q).mapCone c.op) :=
  IsLimit.mapConeEquiv (baseChangeSectionNatIso P Q)
    (isLimit_sectionSpaceFunctor Q.hom (isColimitOfPreserves (tensorLeft P) hc))

/-- A pushout in the slice gives a pullback, with legs given by simultaneous restriction. -/
theorem isPullback_baseChangeMappingSpaces {T U V Z : Over S} {i : T ⟶ U} {j : T ⟶ V}
    {k : U ⟶ Z} {l : V ⟶ Z} (s : IsPushout i j k l) :
    IsPullback ((baseChangeMappingSpaces P Q).map k.op) ((baseChangeMappingSpaces P Q).map l.op)
      ((baseChangeMappingSpaces P Q).map i.op) ((baseChangeMappingSpaces P Q).map j.op) := by
  let {D : WalkingCospan ⥤ (Over S)ᵒᵖ} : PreservesLimit D (baseChangeMappingSpaces P Q) :=
    ⟨fun hc ↦ ⟨IsLimit.ofWhiskerEquivalence (opOpEquivalence WalkingCospan)
      (isLimit_baseChangeMappingSpaces P Q (isColimitCoconeLeftOpOfCone D hc))⟩⟩
  exact (baseChangeMappingSpaces P Q).map_isPullback s.op.flip

/-- Restriction from the original mapping space, without first replacing the objects
by pullbacks along the identity. -/
def restrictMappingSpace (T : Over S) :
    sectionSpace Q.hom P.hom ⟶ (baseChangeMappingSpaces P Q).obj (op T) :=
  (sectionSpaceFunctor Q.hom).map (fst P T).op ≫ (baseChangeSectionIso P Q T).hom

/-- Direct restriction of an original family precomposes its first coordinate with the
source pullback projection, and leaves the parameter alone. -/
theorem restrictMappingSpace_fst (T : Over S) {K : SSet.{u}} (h : K ⟶ sectionSpace Q.hom P.hom) :
    (sectionSpaceHomEquiv _ _ K (h ≫ restrictMappingSpace P Q T)).val ≫ pullback.fst Q.hom T.hom =
      pullback.fst P.hom T.hom ▷ K ≫ (sectionSpaceHomEquiv Q.hom P.hom K h).val := by
  unfold restrictMappingSpace
  erw [← Category.assoc, baseChangeSectionIso_hom_fst, sectionSpaceHomEquiv_comp_map Q.hom (fst P T)]
  rfl

/-- Restricting an original family in two steps agrees with restricting it once. -/
theorem restrictMappingSpace_map {T U : Over S} (k : T ⟶ U) :
    restrictMappingSpace P Q U ≫ (baseChangeMappingSpaces P Q).map k.op =
      restrictMappingSpace P Q T := by
  change (_ ≫ (baseChangeSectionIso P Q U).hom) ≫ (baseChangeSectionIso P Q U).inv ≫ _ ≫ _ = _
  erw [Category.assoc, Iso.hom_inv_id_assoc, ← Category.assoc]
  change ((sectionSpaceFunctor Q.hom).map (fst P U).op ≫
    (sectionSpaceFunctor Q.hom).map (P ◁ k).op) ≫ _ = _
  erw [← Functor.map_comp, ← op_comp, CartesianMonoidalCategory.whiskerLeft_fst]
  rfl

/-- Pullback along the identity identifies the original hom with the simultaneous-base-change
hom by the slice right unitor, whose underlying projection is `pullback.fst`. -/
def mappingSpaceIdBaseIso :
    sectionSpace Q.hom P.hom ≅ (baseChangeMappingSpaces P Q).obj (op (Over.mk (𝟙 S))) :=
  (sectionSpaceFunctor Q.hom).mapIso (ρ_ P).op ≪≫ baseChangeSectionIso P Q _

/-- The identity-base comparison acts by the same restriction as at every other base. -/
theorem mappingSpaceIdBaseIso_hom : (mappingSpaceIdBaseIso P Q).hom =
    restrictMappingSpace P Q (Over.mk (𝟙 S)) := rfl

/-- Gluing in the form used in HTT: the supplied pushout is in simplicial sets, the apex
is the original mapping space over `S`, and both legs restrict the given operands. -/
theorem isPullback_restrictMappingSpace {X Y Z : SSet.{u}} {i : X ⟶ Y} {j : X ⟶ Z}
    {k : Y ⟶ S} {l : Z ⟶ S} (s : IsPushout i j k l) :
    IsPullback (restrictMappingSpace P Q (Over.mk k)) (restrictMappingSpace P Q (Over.mk l))
      ((baseChangeMappingSpaces P Q).map
        (Over.homMk (U := Over.mk (i ≫ k)) (V := Over.mk k) i rfl).op)
      ((baseChangeMappingSpaces P Q).map
        (Over.homMk (U := Over.mk (i ≫ k)) (V := Over.mk l) j s.w.symm).op) := by
  let a := Over.homMk (U := Over.mk (i ≫ k)) (V := Over.mk k) i rfl
  let b := Over.homMk (U := Over.mk (i ≫ k)) (V := Over.mk l) j s.w.symm
  let c := Over.homMk (U := Over.mk k) (V := Over.mk (𝟙 S)) k (Category.comp_id k)
  let d := Over.homMk (U := Over.mk l) (V := Over.mk (𝟙 S)) l (Category.comp_id l)
  have sq : IsPushout a b c d := IsPushout.of_map_of_faithful (Over.forget S) s
  apply (isPullback_baseChangeMappingSpaces P Q sq).of_iso' (mappingSpaceIdBaseIso P Q)
    (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simpa only [mappingSpaceIdBaseIso_hom, Iso.refl_hom, Category.comp_id] using
      restrictMappingSpace_map P Q c
  · simpa only [mappingSpaceIdBaseIso_hom, Iso.refl_hom, Category.comp_id] using
      restrictMappingSpace_map P Q d
  all_goals simp [a, b]

private theorem rightFibrations_map_shape {A B : Over S} (k : A ⟶ B) [Mono k.left]
    (hq : rightFibrations Q.hom) : rightFibrations ((sectionSpaceFunctor Q.hom).map k.op) := by
  let cm := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom k.left Q.hom
  obtain ⟨_, _, _, h⟩ := isPullback_sectionSpaceRestriction k.left Q.hom B.hom cm
  exact rightFibrations.comp_mem _ _
    (rightFibrations.of_isPullback h (rightFibrations_internalHomComparison hq cm))
    (rlp_of_isIso _ (eqToHom (congrArg (sectionSpace Q.hom) k.w)))

/-- At fixed base a mono of shapes acts contravariantly by a Kan fibration. This is the
restriction direction in the proof of Cisinski 4.1.13 (see Hub erratum #1908). -/
theorem sectionSpaceFunctor_map_fibration {A B : Over S} (k : A ⟶ B) [Mono k.left]
    (hq : rightFibrations Q.hom) : Fibration ((sectionSpaceFunctor Q.hom).map k.op) := by
  let : SSet.KanComplex ((sectionSpaceFunctor Q.hom).obj (op A)) := kanComplex_sectionSpace_right hq _
  exact fibration_of_rightFibrations_of_kanComplex _ (rightFibrations_map_shape Q k hq)

/-- If the coefficient is a right fibration, the leg contravariant to a mono is a Kan
fibration. There is no mono assumption on the other arrow of the pushout. -/
theorem baseChangeMappingSpaces_map_fibration {T U : Over S} (k : T ⟶ U) [Mono k.left]
    (hq : rightFibrations Q.hom) : Fibration ((baseChangeMappingSpaces P Q).map k.op) := by
  have : Mono (P ◁ k).left := ⟨fun {Z} a b hab ↦ by
    apply pullback.hom_ext
    · simpa only [Category.assoc, Over.whiskerLeft_left_fst] using
        congrArg (· ≫ pullback.fst P.hom U.hom) hab
    · apply (cancel_mono k.left).mp
      simpa only [Category.assoc, Over.whiskerLeft_left_snd] using
        congrArg (· ≫ pullback.snd P.hom U.hom) hab⟩
  have : Fibration ((sectionSpaceFunctor Q.hom).map (P ◁ k).op) :=
    sectionSpaceFunctor_map_fibration Q (P ◁ k) hq
  change Fibration ((baseChangeSectionIso P Q U).inv ≫
    (sectionSpaceFunctor Q.hom).map (P ◁ k).op ≫ (baseChangeSectionIso P Q T).hom)
  infer_instance

/-- The pullback of a right fibration as an object of the enriched full subcategory. -/
def RightFibrationCategory.baseChange (P : RightFibrationCategory S) {T : SSet.{u}} (t : T ⟶ S) :
    RightFibrationCategory T :=
  ⟨(Over.pullback t).obj P.obj, rightFibrations.pullback_snd _ _ P.property⟩

/-- With right-fibrant operands these are the actual simplicial homs in `RFib(T)`. -/
theorem baseChangeMappingSpaces_rfib_obj (A B : RightFibrationCategory S) (T : Over S) :
    (baseChangeMappingSpaces A.obj B.obj).obj (op T) =
      (A.baseChange T.hom ⟶[SSet] B.baseChange T.hom) := rfl

end

end LeanFormalizations.Quasicategories
