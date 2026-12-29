module

import RiehlVerity.InfinityCosmos.JointRepresentativeTransport
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import LeanFormalizations.Quasicategories.KanReplacement
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open scoped Simplicial

open CategoryTheory Limits SimplicialCategory SSet

universe v

namespace LeanFormalizations.JointRepresentativeTransportTests

open Quasicategories InfinityCosmos HomotopyTwoCategory CompleteSegalSpaces JointRepresentativeTransport

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

local instance css (A B : CompleteSegalSpace.{v}) : (sHom A B).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory A B

local instance qcat (A B : QCat.{v}) : (sHom A B).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A B

private theorem compose {A B C : SSet.{v}} [A.KanComplex] [B.KanComplex] [C.KanComplex]
    {p : A ⟶ B} {q : B ⟶ C} (hp : HasSimplicialHomotopyInverse p)
    (hq : HasSimplicialHomotopyInverse q) : HasSimplicialHomotopyInverse (p ≫ q) := by
  rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at hp hq ⊢
  rw [Functor.map_comp]
  infer_instance

section

variable {X Y : CompleteSegalSpace.{v}} {f f' : of X ⟶ of Y}
    {g g' : of Y ⟶ of X} (i : f ≅ f') (j : g ≅ g')

local notation "E" => rowZeroNativeEnrichedFunctor
local notation "e" => rowZeroNative_hom_categoricalEquivalence
local notation "r" => jointAdjunctionRepresentativesMap f' g' E (e _ _) (e _ _) (e _ _) (e _ _)
local notation "a" => CategoryTheory.Functor.obj (mapHom E X Y) f'
local notation "b" => CategoryTheory.Functor.obj (mapHom E Y X) g'

include i j in
theorem rowZero_after :
    ∃ t : (jointAdjunctionRepresentatives f g : SSet.{v}) ⟶
        (jointAdjunctionRepresentatives a b : SSet.{v}),
      HasSimplicialHomotopyInverse t ∧
      ∀ c, jointAdjunctionComponentsEquiv a b (mapπ₀ t c) =
        (mapEnriched E).mapAdjunction (transportRightAdjoint
          (transportLeftAdjoint (jointAdjunctionComponentsEquiv f g c) i.symm) j.symm) := by
  obtain ⟨_, _, _, _, t, _, _, _, _, _, _, ht, _, h⟩ := joint i j
  let := jointAdjunctionRepresentatives_kanComplex f g
  let := jointAdjunctionRepresentatives_kanComplex f' g'
  let := jointAdjunctionRepresentatives_kanComplex a b
  refine ⟨t ≫ r, compose ht (hasSimplicialHomotopyInverse_jointAdjunctionRepresentativesMap
    f' g' E (e _ _) (e _ _) (e _ _) (e _ _)), fun c ↦ ?_⟩
  rw [mapπ₀_comp_apply, jointAdjunctionRepresentativesMap_components, h]

end

section

variable {X Y : QCat.{v}} {f f' : of X ⟶ of Y}
    {g g' : of Y ⟶ of X} (i : f ≅ f') (j : g ≅ g')

local notation "E" => coherentNerveNativeEnrichedFunctor
local notation "e" => coherentNerveNative_hom_categoricalEquivalence
local notation "r" => jointAdjunctionRepresentativesMap f' g' E (e _ _) (e _ _) (e _ _) (e _ _)
local notation "a" => CategoryTheory.Functor.obj (mapHom E X Y) f'
local notation "b" => CategoryTheory.Functor.obj (mapHom E Y X) g'

include i j in
theorem coherentNerve_after :
    ∃ t : (jointAdjunctionRepresentatives f g : SSet.{v}) ⟶
        (jointAdjunctionRepresentatives a b : SSet.{v}),
      HasSimplicialHomotopyInverse t ∧
      ∀ c, jointAdjunctionComponentsEquiv a b (mapπ₀ t c) =
        (mapEnriched E).mapAdjunction (transportRightAdjoint
          (transportLeftAdjoint (jointAdjunctionComponentsEquiv f g c) i.symm) j.symm) := by
  obtain ⟨_, _, _, _, t, _, _, _, _, _, _, ht, _, h⟩ := joint i j
  let := jointAdjunctionRepresentatives_kanComplex f g
  let := jointAdjunctionRepresentatives_kanComplex f' g'
  let := jointAdjunctionRepresentatives_kanComplex a b
  refine ⟨t ≫ r, compose ht (hasSimplicialHomotopyInverse_jointAdjunctionRepresentativesMap
    f' g' E (e _ _) (e _ _) (e _ _) (e _ _)), fun c ↦ ?_⟩
  rw [mapπ₀_comp_apply, jointAdjunctionRepresentativesMap_components, h]

end

theorem collapse :
    let I : QCat.{0} := ⟨coherentIso, inferInstance⟩
    let T : QCat.{0} := ⟨⊤_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨innerFibrations.of_isIso _⟩⟩
    let p : I ⟶ T := ObjectProperty.homMk (terminal.from coherentIso)
    ∃ q : T ⟶ I, p ≫ q ≠ 𝟙 I ∧
      ∃ t : (jointAdjunctionRepresentatives (𝟙 (of I)) (𝟙 (of I)) : SSet.{0}) ⟶
          (jointAdjunctionRepresentatives (ofHom (p ≫ q)) (ofHom (p ≫ q)) : SSet.{0}),
        HasSimplicialHomotopyInverse t ∧
        Nonempty (π₀ (jointAdjunctionRepresentatives (ofHom (p ≫ q)) (ofHom (p ≫ q)) : SSet.{0})) := by
  intro I T p
  have hp : IsRepresentableEquivalence p :=
    (QCat.categoricalEquivalences_iff_representable p).1
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
  let a := equivalenceOfRepresentableEquivalence quasicategoryInfinityCosmos hp
  let q : T ⟶ I := a.inv
  let i : ofHom (𝟙 I) ≅ ofHom (p ≫ q) := a.unit
  obtain ⟨_, _, _, _, t, _, _, _, _, _, _, ht, _, _⟩ := joint i i
  let c := (jointAdjunctionComponentsEquiv (𝟙 (of I)) (𝟙 (of I))).symm
    (Bicategory.Adjunction.id (of I))
  refine ⟨q, ?_, t, ht, ⟨mapπ₀ t c⟩⟩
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

end LeanFormalizations.JointRepresentativeTransportTests
