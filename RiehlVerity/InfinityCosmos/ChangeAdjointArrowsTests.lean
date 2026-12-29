module

import RiehlVerity.InfinityCosmos.ChangeAdjointArrows
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open scoped Simplicial

open CategoryTheory Limits SimplicialCategory SSet

universe v

namespace LeanFormalizations.ChangeAdjointArrowsTests

open InfinityCosmos HomotopyTwoCategory CompleteSegalSpaces ChangeAdjointArrows

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

local instance css (A B : CompleteSegalSpace.{v}) : (sHom A B).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory A B

local instance qcat (A B : QCat.{v}) : (sHom A B).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A B


section

variable {X Y : CompleteSegalSpace.{v}} {f f' : of X ⟶ of Y}
    {g g' : of Y ⟶ of X} (i : f ≅ f') (j : g ≅ g')

local notation "E" => rowZeroNativeEnrichedFunctor
local notation "e" => rowZeroNative_hom_categoricalEquivalence
local notation "H" => mapEnriched E

theorem rowZero_square (c : π₀ (jointAdjunctionRepresentatives f g : SSet.{v})) :
    mapπ₀ (jointAdjunctionRepresentativesMap f' g' E (e _ _) (e _ _) (e _ _) (e _ _))
      (components i j c) =
    components (X := (E).obj X) (Y := (E).obj Y) ((H).map₂Iso i) ((H).map₂Iso j)
      (mapπ₀ (jointAdjunctionRepresentativesMap f g E (e _ _) (e _ _) (e _ _) (e _ _)) c) :=
  components_natural i j E (e _ _) (e _ _) (e _ _) (e _ _) c

end

section

variable {X Y : QCat.{v}} {f f' : of X ⟶ of Y}
    {g g' : of Y ⟶ of X} (i : f ≅ f') (j : g ≅ g')

local notation "E" => coherentNerveNativeEnrichedFunctor
local notation "e" => coherentNerveNative_hom_categoricalEquivalence
local notation "H" => mapEnriched E

theorem coherentNerve_square (c : π₀ (jointAdjunctionRepresentatives f g : SSet.{v})) :
    mapπ₀ (jointAdjunctionRepresentativesMap f' g' E (e _ _) (e _ _) (e _ _) (e _ _))
      (components i j c) =
    components (X := (E).obj X) (Y := (E).obj Y) ((H).map₂Iso i) ((H).map₂Iso j)
      (mapπ₀ (jointAdjunctionRepresentativesMap f g E (e _ _) (e _ _) (e _ _) (e _ _)) c) :=
  components_natural i j E (e _ _) (e _ _) (e _ _) (e _ _) c

end

theorem collapse :
    let I : QCat.{0} := ⟨coherentIso, inferInstance⟩
    let T : QCat.{0} := ⟨⊤_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨innerFibrations.of_isIso _⟩⟩
    let p : I ⟶ T := ObjectProperty.homMk (terminal.from coherentIso)
    ∃ q : T ⟶ I, p ≫ q ≠ 𝟙 I ∧ IsRepresentableEquivalence (p ≫ q) ∧
      Nonempty (π₀ (jointAdjunctionRepresentatives (ofHom (p ≫ q)) (ofHom (p ≫ q)) : SSet.{0})) := by
  intro I T p
  have hp : IsRepresentableEquivalence p :=
    (QCat.categoricalEquivalences_iff_representable p).1
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
  let a := equivalenceOfRepresentableEquivalence quasicategoryInfinityCosmos hp
  let q : T ⟶ I := a.inv
  let i : ofHom (𝟙 I) ≅ ofHom (p ≫ q) := a.unit
  have h := (byInterval quasicategoryInfinityCosmos i).mp
    ((QCat.categoricalEquivalences_iff_representable (𝟙 I)).mp (categoricalEquivalences.id_mem I.obj))

  let c := (jointAdjunctionComponentsEquiv (𝟙 (of I)) (𝟙 (of I))).symm
    (Bicategory.Adjunction.id (of I))
  refine ⟨q, ?_, h, ⟨components i i c⟩⟩
  intro he
  have same : p.hom.app _ coherentIso.x₀ = p.hom.app _ coherentIso.x₁ := by
    apply yonedaEquiv.symm.injective
    exact terminal.hom_ext _ _
  have hh : (p ≫ q).hom.app _ coherentIso.x₀ = (p ≫ q).hom.app _ coherentIso.x₁ :=
    congrArg (fun x ↦ q.hom.app _ x) same
  rw [he] at hh
  exact Bool.false_ne_true (congrArg (fun v : coherentIso.{0} _⦋0⦌ ↦
    WalkingIso.equivBool (v.obj 0)) hh)

end

end LeanFormalizations.ChangeAdjointArrowsTests
