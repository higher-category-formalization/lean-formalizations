module

public import LeanFormalizations.Quasicategories.EnrichedOver
public import LeanFormalizations.Quasicategories.SectionSpaceLimits
public import LeanFormalizations.Quasicategories.Cofinality
public import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
# The simplicial category of right fibrations

[HTT Notation 2.2.3.8](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L595-L608)
uses the full subcategory of the slice on right fibrations. Its simplicial homs are the
actual section spaces of [Cisinski §4.1.12, printed p. 141](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=157).
Restriction acts in the
source and postcomposition in the coefficient. The Kan condition uses only the target.
This is not the homotopy category of a contravariant model structure.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open CartesianMonoidalCategory (toUnit toUnit_unique isTerminalTensorUnit)
open scoped Simplicial MonoidalClosed

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private theorem diagramPoint_eq {X S : SSet.{u}} (f : X ⟶ S) :
    functionSpaceDiagramPoint f = (isTerminalTensorUnit.uniqueUpToIso
      SSet.stdSimplex.isTerminalObj₀).inv ≫ curry' f := by
  apply SSet.yonedaEquiv.injective
  simp only [functionSpaceDiagramPoint, Equiv.apply_symm_apply, SSet.functionSpaceVertexEquiv,
    Equiv.trans_apply, curryHomEquiv'_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]

/-- Choose the actual section spaces, not merely isomorphic representatives, as strict
hom fibers. The diagram is classified by a standard 0-simplex, whereas the point of
an enriched hom has domain the monoidal unit. -/
def sectionSpaceFibers (S : SSet.{u}) : EnrichedOver.Fibers SSet.{u} S where
  obj a b := sectionSpace b.hom a.hom
  ι a b := pullback.fst _ _
  isPullback a b := by
    rw [enrichedOrdinaryCategorySelf_eHomWhiskerLeft, enrichedOrdinaryCategorySelf_homEquiv]
    refine (IsPullback.of_hasPullback ((ihom a.left).map b.hom)
      (functionSpaceDiagramPoint a.hom)).of_iso (Iso.refl _) (Iso.refl _)
      (isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀).symm (Iso.refl _)
      (by simp) (toUnit_unique _ _) (by simp) ?_
    simpa using diagramPoint_eq a.hom

namespace SectionEnrichedSlice

variable {S : SSet.{u}}

/-- The enrichment of the ordinary slice with homs given by section spaces. Local to
`open scoped SectionEnrichedSlice`; no global choice of slice homs is required. -/
scoped instance enrichment : SimplicialCategory (Over S) := (sectionSpaceFibers S).enrichment

end SectionEnrichedSlice

open scoped SectionEnrichedSlice

namespace SectionEnrichedSlice

variable {S : SSet.{u}}

private theorem restrict_fst {A B X : SSet.{u}} (p : X ⟶ S) (i : A ⟶ B) (a : A ⟶ S)
    (b : B ⟶ S) (w : i ≫ b = a) :
    (sectionSpaceRestriction i p b ≫ eqToHom (congrArg (sectionSpace p) w)) ≫
      pullback.fst _ _ = pullback.fst _ _ ≫ (pre i).app X := by
  subst a
  simp [sectionSpaceRestriction]

/-- Postcomposition in the enriched slice is the given coefficient map on sections. -/
theorem whiskerLeft (a : Over S) {b c : Over S} (g : b ⟶ c) :
    eHomWhiskerLeft SSet a g = sectionSpacePostcompose b.hom c.hom g.left g.w a.hom := by
  let F := sectionSpaceFibers S
  apply F.hom_ext
  change ((ρ_ _).inv ≫ _ ◁ F.point g ≫ F.comp a b c) ≫ F.ι a c = _
  rw [Category.assoc, Category.assoc, F.comp_ι, whiskerLeft_comp_tensorHom_assoc, F.point_ι]
  change _ = sectionSpacePostcompose b.hom c.hom g.left g.w a.hom ≫ pullback.fst _ _
  rw [sectionSpacePostcompose, pullback.lift_fst,
    ← enrichedOrdinaryCategorySelf_eHomWhiskerLeft SSet a.left g.left]
  simp only [eHomWhiskerLeft, tensorHom_def_assoc]
  exact (rightUnitor_inv_naturality_assoc (F.ι a b) _).symm

/-- Precomposition in the enriched slice is the contravariant restriction of sections. -/
theorem whiskerRight {a b : Over S} (i : a ⟶ b) (c : Over S) :
    eHomWhiskerRight SSet i c = (sectionSpaceFunctor c.hom).map i.op := by
  let F := sectionSpaceFibers S
  apply F.hom_ext
  change ((λ_ _).inv ≫ F.point i ▷ _ ≫ F.comp a b c) ≫ F.ι a c = _
  rw [Category.assoc, Category.assoc, F.comp_ι, whiskerRight_comp_tensorHom_assoc, F.point_ι]
  change _ = (sectionSpaceRestriction i.left c.hom b.hom ≫ _) ≫ pullback.fst _ _
  rw [restrict_fst c.hom i.left a.hom b.hom i.w,
    ← enrichedOrdinaryCategorySelf_eHomWhiskerRight SSet i.left c.left]
  simp only [eHomWhiskerRight, tensorHom_def'_assoc]
  exact (leftUnitor_inv_naturality_assoc (F.ι b c) _).symm

end SectionEnrichedSlice

/-- HTT Notation 2.2.3.8: the full subcategory on right fibrations, with all
strictly commuting triangles as its ordinary morphisms. -/
def RightFibrationCategory (S : SSet.{u}) :=
  ObjectProperty.FullSubcategory (fun a : Over S ↦ rightFibrations a.hom)

namespace RightFibrationCategory

variable {S : SSet.{u}}

instance : Category (RightFibrationCategory S) :=
  inferInstanceAs (Category (ObjectProperty.FullSubcategory (fun a : Over S ↦ rightFibrations a.hom)))

instance : SimplicialCategory (RightFibrationCategory S) :=
  inferInstanceAs (SimplicialCategory
    (ObjectProperty.FullSubcategory (fun a : Over S ↦ rightFibrations a.hom)))

/-- The enriched full inclusion into the slice acts by identity on each section space. -/
def inclusion (S : SSet.{u}) : EnrichedFunctor SSet (RightFibrationCategory S) (Over S) where
  obj a := a.obj
  map _ _ := 𝟙 _
  map_id a := Category.comp_id _
  map_comp a b c := by
    let m := (sectionSpaceFibers S).comp a.obj b.obj c.obj
    change m ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ m
    rw [Category.comp_id, id_tensorHom_id, Category.id_comp]

/-- On the full subcategory, composition with a strict triangle on the target side
is the existing map of section spaces. -/
theorem whiskerLeft (a : RightFibrationCategory S) {b c : RightFibrationCategory S} (g : b ⟶ c) :
    eHomWhiskerLeft SSet a g =
      sectionSpacePostcompose b.obj.hom c.obj.hom g.hom.left g.hom.w a.obj.hom :=
  SectionEnrichedSlice.whiskerLeft a.obj g.hom

/-- On the source side the enriched map is restriction, in the opposite direction. -/
theorem whiskerRight {a b : RightFibrationCategory S} (i : a ⟶ b) (c : RightFibrationCategory S) :
    eHomWhiskerRight SSet i c = (sectionSpaceFunctor c.obj.hom).map i.hom.op :=
  SectionEnrichedSlice.whiskerRight i.hom c.obj

/-- The mapping space is Kan by right fibrancy of its coefficient. -/
instance homKan (a b : RightFibrationCategory S) : SSet.KanComplex (a ⟶[SSet] b) :=
  kanComplex_sectionSpace_right b.property a.obj.hom

/-- The coherent nerve of this full simplicial category is a quasicategory. -/
instance nerveQuasicategory (S : SSet.{u}) :
    SSet.Quasicategory (SimplicialNerve (RightFibrationCategory S)) :=
  SimplicialNerve.quasicategory _

end RightFibrationCategory

end

end LeanFormalizations.Quasicategories
