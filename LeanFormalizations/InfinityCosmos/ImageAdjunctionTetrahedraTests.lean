module

import LeanFormalizations.InfinityCosmos.ImageAdjunctionTetrahedra
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import LeanFormalizations.InfinityCosmos.TransposeHigherPaths
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import all LeanFormalizations.InfinityCosmos.TransposeHigherPathsTests

/-!
# The coherent nerve on joint tetrahedra and the two endpoint comparisons

The two sides may choose their transpose data independently. The joint
spaces in the middle are compared on actual diagrams.
The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory SimplicialCategory SSet
open scoped Simplicial

namespace LeanFormalizations.ImageAdjunctionTetrahedraTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories
open Transpose TransposePathTransport

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev E := coherentNerveCosmologicalFunctor.{0}.enriched

local instance source (U V : QCat.{0}) : (sHom U V).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory U V

local instance target (U V : CompleteSegalSpace.{0}) : (sHom U V).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory U V

local notation "V" => SimplicialCategory.homEquiv'

universe u
variable {X Y : QCat.{0}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)

local notation "Ff" => imageArrow E f
local notation "Fg" => imageArrow E g
local notation "η'" => imageUnit f g η E
local notation "ε'" => imageCounit f g ε E
local notation "α'" => imageRight f g η ε α E
local notation "β'" => imageLeft f g η ε β E
local notation "J" => tetrahedra f g η ε α β
local notation "N" => imageTetrahedraMap f g η ε α β E

theorem nerveComparison {P : SSet.{0}} (a : P ⟶ J) :
    HasSimplicialHomotopyInverse N ∧
      (tetrahedraEquiv Ff Fg η' ε' α' β' P (a ≫ N)).val =
        ((tetrahedraEquiv f g η ε α β P a).val.1 ≫ E.map Y Y,
         (tetrahedraEquiv f g η ε α β P a).val.2 ≫ E.map Y Y) :=
  ⟨hasSimplicialHomotopyInverse_imageTetrahedraMap f g η ε α β E
    (coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence Y Y),
    imageTetrahedraMap_diagrams f g η ε α β E a⟩

section

variable {C : Type u} [Category.{0} C] [SimplicialCategory C] {A B : C}
  {l : of A ⟶ of B} {d : of B ⟶ of A}
  {e : (sHom A A).Edge (V A A (𝟙 (of A))) (V A A (l ≫ d))}
  {c : (sHom B B).Edge (V B B (d ≫ l)) (V B B (𝟙 (of B)))}
  (a : RightFiller l d e c) (b : LeftFiller l d e c)

private def Endpoints : Prop :=
  ∃ (m : UnitChoice l d e) (n : CounitChoice l d c)
    (D : CounitPasting l d e c b m n)
    (ρ : SSet.Homotopy (n.map ≫ m.map) (𝟙 _)) (r : Δ[1] ⟶ K l d)
    (z w : Δ[0] ⟶ overUnit m.map n.map r)
    (k : tetrahedra l d e c a b ⟶ sectionPaths m.map n.map r z w),
    stdSimplex.δ 1 ≫ r = vertex (Edge.id (V B A d)) ≫ n.map ∧
    stdSimplex.δ 0 ≫ r = vertex c ∧
    value m.map n.map r z 1 = vertex (Edge.id (V B A d)) ≫ n.map ≫ family D.trace.homotopy ∧
    value m.map n.map r w 1 = vertex (Edge.id (V B A d)) ≫ family ρ ≫ (ihom Δ[1]).map n.map ∧
    HasSimplicialHomotopyInverse k ∧
    ∀ j : Fin 2, HasSimplicialHomotopyInverse (k ≫ evaluatePaths m.map n.map r z w j)

private theorem endpointsOf [Quasicategory (sHom B A)] [Quasicategory (sHom B B)] :
    Endpoints a b :=
  TransposeHigherPathsTests.parameters a b

end

theorem endpointSpan :
    Endpoints α β ∧ HasSimplicialHomotopyInverse N ∧ Endpoints α' β' :=
  ⟨endpointsOf α β, (nerveComparison f g η ε α β (𝟙 _)).1, endpointsOf α' β'⟩

theorem unique {P : SSet.{0}} (a : P ⟶ J) (b : P ⟶ tetrahedra Ff Fg η' ε' α' β')
    (h : (tetrahedraEquiv Ff Fg η' ε' α' β' P b).val =
      ((tetrahedraEquiv f g η ε α β P a).val.1 ≫ E.map Y Y,
       (tetrahedraEquiv f g η ε α β P a).val.2 ≫ E.map Y Y)) :
    b = a ≫ N :=
  (tetrahedraEquiv Ff Fg η' ε' α' β' P).injective
    (Subtype.ext (h.trans (nerveComparison f g η ε α β a).2.symm))

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    ∃ (a : RightFiller i i (Identity.unit A) (Identity.counit A))
      (b : LeftFiller i i (Identity.unit A) (Identity.counit A)),
      Nonempty ((tetrahedra (imageArrow E i) (imageArrow E i)
        (imageUnit i i (Identity.unit A) E) (imageCounit i i (Identity.counit A) E)
        (imageRight i i _ _ a E) (imageLeft i i _ _ b E)) _⦋0⦌) := by
  obtain ⟨a, b, _, _, ⟨x⟩⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  exact ⟨a, b, ⟨(imageTetrahedraMap i i _ _ a b E).app _ x⟩⟩

end

end LeanFormalizations.ImageAdjunctionTetrahedraTests
