module

public import LeanFormalizations.Quasicategories.BaseChangeMappingSpaces
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# The simplicial pullback functor on right fibrations

In [HTT 2.2.3.11](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L639-L686),
restriction acts on the unlocalized simplicial categories and preserves the arrows to be
inverted. We use the section-space maps of the strict pullback square, with the enriched
composition of `RightFibrationCategory`, and compare the induced maps of strict vertex fibers
from [HTT 2.2.3.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L460-L467).
This is restriction before passage to the homotopy category in Cisinski §4.4.8.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial MonoidalClosed

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

open scoped SectionEnrichedSlice

namespace SectionEnrichedSlice

variable {S T : SSet.{u}}

private theorem uncurry_pair {X Y Z K L : SSet.{u}} (h : K ⟶ (ihom X).obj Y)
    (k : L ⟶ (ihom Y).obj Z) :
    uncurry ((h ⊗ₘ k) ≫ MonoidalClosed.comp X Y Z) =
      (α_ X K L).inv ≫ uncurry h ▷ L ≫ uncurry k := by
  rw [uncurry_natural_left, MonoidalClosed.comp, uncurry_curry, compTranspose,
    ← id_tensorHom, associator_inv_naturality_assoc, id_tensorHom,
    tensorHom_comp_whiskerRight_assoc, ← uncurry_eq, tensorHom_def_assoc, uncurry_eq k]
  rfl

/-- Compose two section families with independent parameters. First evaluate the `K`-family,
then the `L`-family; the latter still has access to its original parameter. -/
theorem family_comp (A B C : Over S) {K L : SSet.{u}}
    (h : K ⟶ sectionSpace B.hom A.hom) (k : L ⟶ sectionSpace C.hom B.hom) :
    (sectionSpaceHomEquiv C.hom A.hom (K ⊗ L) ((h ⊗ₘ k) ≫ eComp SSet A B C)).val =
      (α_ A.left K L).inv ≫ (sectionSpaceHomEquiv B.hom A.hom K h).val ▷ L ≫
        (sectionSpaceHomEquiv C.hom B.hom L k).val := by
  let F := sectionSpaceFibers S
  change uncurry (((h ⊗ₘ k) ≫ F.comp A B C) ≫ F.ι A C) = _
  erw [Category.assoc, F.comp_ι, tensorHom_comp_tensorHom_assoc]
  exact uncurry_pair _ _

private theorem point_value {A B : Over S} (f : A ⟶ B) :
    (sectionSpaceHomEquiv B.hom A.hom _ (eHomEquiv SSet f)).val = (ρ_ A.left).hom ≫ f.left := by
  let F := sectionSpaceFibers S
  change uncurry (F.point f ≫ F.ι A B) = _
  rw [F.point_ι, enrichedOrdinaryCategorySelf_homEquiv, curry', uncurry_curry]

/-- A strict triangle, as an enriched unit point, goes to its ordinary slice pullback. -/
theorem point_restrict {A B : Over S} (f : A ⟶ B) (t : T ⟶ S) :
    eHomEquiv SSet f ≫ restrictMappingSpace A B (Over.mk t) =
      eHomEquiv SSet ((Over.pullback t).map f) := by
  let F := Over.pullback t
  apply (sectionSpaceHomEquiv (F.obj B).hom (F.obj A).hom _).injective
  apply Subtype.ext
  apply pullback.hom_ext
  · erw [restrictMappingSpace_fst A B (Over.mk t), point_value f, point_value (F.map f),
      rightUnitor_naturality_assoc]
    simp [F]
  · exact ((sectionSpaceHomEquiv (F.obj B).hom (F.obj A).hom _ _).property).trans
      (sectionSpaceHomEquiv (F.obj B).hom (F.obj A).hom _ _).property.symm

/-- Restriction preserves the binary composition morphism on the full enriched hom objects. -/
theorem restrict_comp (A B C : Over S) (t : T ⟶ S) :
    eComp SSet A B C ≫ restrictMappingSpace A C (Over.mk t) =
      (restrictMappingSpace A B (Over.mk t) ⊗ₘ restrictMappingSpace B C (Over.mk t)) ≫
        eComp SSet ((Over.pullback t).obj A) ((Over.pullback t).obj B) ((Over.pullback t).obj C) := by
  let F := Over.pullback t
  let K := sectionSpace B.hom A.hom
  let L := sectionSpace C.hom B.hom
  let r := restrictMappingSpace A B (Over.mk t)
  let s := restrictMappingSpace B C (Over.mk t)
  have eval₁ := restrictMappingSpace_fst A B (Over.mk t) (𝟙 K)
  have eval₂ := restrictMappingSpace_fst B C (Over.mk t) (𝟙 L)
  erw [Category.id_comp] at eval₁ eval₂
  have comp := family_comp A B C (𝟙 K) (𝟙 L)
  erw [id_tensorHom_id, Category.id_comp] at comp
  apply (sectionSpaceHomEquiv (F.obj C).hom (F.obj A).hom (K ⊗ L)).injective
  apply Subtype.ext
  apply pullback.hom_ext
  · erw [restrictMappingSpace_fst A C (Over.mk t), comp,
      family_comp (F.obj A) (F.obj B) (F.obj C) r s, Category.assoc, Category.assoc, eval₂,
      associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, eval₁]
    rfl
  · exact ((sectionSpaceHomEquiv (F.obj C).hom (F.obj A).hom _ _).property).trans
      (sectionSpaceHomEquiv (F.obj C).hom (F.obj A).hom _ _).property.symm

/-- Simplicial restriction on the entire strict slice, with its section-space enrichment. -/
def pullbackFunctor (t : T ⟶ S) : EnrichedFunctor SSet (Over S) (Over T) where
  obj := (Over.pullback t).obj
  map A B := restrictMappingSpace A B (Over.mk t)
  map_id A := by
    have h := point_restrict (𝟙 A) t
    erw [(Over.pullback t).map_id, eHomEquiv_id, eHomEquiv_id] at h
    exact h
  map_comp A B C := restrict_comp A B C t

end SectionEnrichedSlice

namespace RightFibrationCategory

variable {S T : SSet.{u}}

/-- Base change on the simplicial category of right fibrations, before localization. -/
def pullbackFunctor (t : T ⟶ S) :
    EnrichedFunctor SSet (RightFibrationCategory S) (RightFibrationCategory T) where
  obj A := A.baseChange t
  map A B := (SectionEnrichedSlice.pullbackFunctor t).map A.obj B.obj
  map_id A := (SectionEnrichedSlice.pullbackFunctor t).map_id A.obj
  map_comp A B C := (SectionEnrichedSlice.pullbackFunctor t).map_comp A.obj B.obj C.obj

/-- Ordinary restriction of strict triangles. Unit points of `pullbackFunctor` give this
same action, as opposed to just agreeing in the homotopy category. -/
def pullbackOrdinary (t : T ⟶ S) : RightFibrationCategory S ⥤ RightFibrationCategory T where
  obj A := A.baseChange t
  map f := ⟨(Over.pullback t).map f.hom⟩
  map_id A := InducedCategory.hom_ext ((Over.pullback t).map_id A.obj)
  map_comp f g := InducedCategory.hom_ext ((Over.pullback t).map_comp f.hom g.hom)

/-- The simplicial functor acts on the point of a triangle by pulling back that triangle. -/
theorem pullbackFunctor_point {A B : RightFibrationCategory S} (f : A ⟶ B) (t : T ⟶ S) :
    eHomEquiv SSet f ≫ (pullbackFunctor t).map A B =
      eHomEquiv SSet ((pullbackOrdinary t).map f) :=
  SectionEnrichedSlice.point_restrict f.hom t

/-- Successive strict pullbacks compute the actual original fiber at the composite vertex. -/
def fiberBaseChangeIso (A : Over S) (t : T ⟶ S) (v : (Δ[0] : SSet.{u}) ⟶ T) :
    pullback ((Over.pullback t).obj A).hom v ≅ pullback A.hom (v ≫ t) :=
  pullbackLeftPullbackSndIso A.hom t v

/-- Both paths induce the same map on strict fibers, under the canonical pasting isomorphisms. -/
theorem fiberBaseChange_naturality {A B : Over S} (f : A ⟶ B) (t : T ⟶ S)
    (v : (Δ[0] : SSet.{u}) ⟶ T) :
    vertexFiberMap _ _ ((Over.pullback t).map f).left ((Over.pullback t).map f).w v ≫
      (fiberBaseChangeIso B t v).hom =
    (fiberBaseChangeIso A t v).hom ≫ vertexFiberMap _ _ f.left f.w (v ≫ t) := by
  apply pullback.hom_ext <;> simp [fiberBaseChangeIso, vertexFiberMap]

/-- HTT 2.2.3.2: the actual fiber map at every vertex is a simplicial homotopy equivalence. -/
def pointwiseEquivalences (S : SSet.{u}) : MorphismProperty (RightFibrationCategory S) :=
  fun A B f ↦ ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
    HasSimplicialHomotopyInverse (vertexFiberMap A.obj.hom B.obj.hom f.hom.left f.hom.w v)

/-- A single fiber test upstairs is equivalent to the downstairs test at the image vertex. -/
theorem fiberTest_baseChange_iff {A B : RightFibrationCategory S} (f : A ⟶ B) (t : T ⟶ S)
    (v : (Δ[0] : SSet.{u}) ⟶ T) :
    HasSimplicialHomotopyInverse (vertexFiberMap _ _ ((Over.pullback t).map f.hom).left
      ((Over.pullback t).map f.hom).w v) ↔
    HasSimplicialHomotopyInverse (vertexFiberMap _ _ f.hom.left f.hom.w (v ≫ t)) := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let := kanComplex_pullback_of_rightFibrations _ A.property (v ≫ t)
  let := kanComplex_pullback_of_rightFibrations _ B.property (v ≫ t)
  let : (pullback ((Over.pullback t).obj A.obj).hom v).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (A.baseChange t).property v
  let : (pullback ((Over.pullback t).obj B.obj).hom v).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (B.baseChange t).property v
  let a := fiberBaseChangeIso A.obj t v
  let b := fiberBaseChangeIso B.obj t v
  have w := fiberBaseChange_naturality f.hom t v
  constructor
  · exact hasSimplicialHomotopyInverse_of_iso_square _ _ a.hom b.hom w
  · apply hasSimplicialHomotopyInverse_of_iso_square _ _ a.inv b.inv
    erw [Iso.comp_inv_eq, Category.assoc, w, Iso.inv_hom_id_assoc]

/-- Base change preserves the class of pointwise equivalences to be inverted in HTT 2.2.3.11. -/
theorem pointwiseEquivalences_pullback {A B : RightFibrationCategory S} (f : A ⟶ B)
    (hf : pointwiseEquivalences S f) (t : T ⟶ S) :
    pointwiseEquivalences T ((pullbackOrdinary t).map f) :=
  fun v ↦ (fiberTest_baseChange_iff f t v).2 (hf (v ≫ t))

end RightFibrationCategory
end
end LeanFormalizations.Quasicategories
