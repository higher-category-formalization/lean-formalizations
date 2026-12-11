module

public import LeanFormalizations.InfinityCosmos.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Cosmological functors

A cosmological functor is a simplicially enriched functor that preserves
the chosen isofibrations and all the cosmological limits, as in
Riehl–Verity, *Elements of ∞-Category Theory*, Definition 1.3.1.
-/

@[expose] public section

open CategoryTheory Enriched Limits Opposite SimplicialCategory
open scoped Simplicial

universe u v w j k

namespace LeanFormalizations

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  [SimplicialCategory C] [SimplicialCategory D]

namespace InfinityCosmos

/-- Forget a simplicial functor to the given ordinary categories, using the
vertex equivalences of their enrichments. -/
def underlyingFunctor (F : EnrichedFunctor SSet.{v} C D) : C ⥤ D :=
  ForgetEnrichment.equivInverse SSet.{v} C ⋙ F.forget ⋙ ForgetEnrichment.equivFunctor SSet.{v} D

end InfinityCosmos

open InfinityCosmos

/-- A simplicially enriched functor preserving cosmological limits and the
specified isofibrations. For a conical limit, ordinary preservation suffices:
the target has the corresponding conical limit, so its simplicial
representables preserve every ordinary limiting cone of the image diagram.
Cotensor preservation uses the image of the chosen evaluation map. -/
structure CosmologicalFunctor (K : InfinityCosmos C) (L : InfinityCosmos D) where
  /-- The simplicially enriched functor. -/
  enriched : EnrichedFunctor SSet.{v} C D
  /-- The underlying functor carries chosen isofibrations to chosen isofibrations. -/
  preservesIsofibrations {X Y : C} {f : X ⟶ Y} (h : K.isofibrations f) :
    L.isofibrations ((underlyingFunctor enriched).map f)
  /-- The underlying functor preserves terminal objects. -/
  preservesTerminal : PreservesLimitsOfShape (Discrete.{0} PEmpty) (underlyingFunctor enriched)
  /-- The underlying functor preserves products indexed in the simplicial hom universe. -/
  preservesProducts (J : Type v) : PreservesLimitsOfShape (Discrete J) (underlyingFunctor enriched)
  /-- The underlying functor preserves pullbacks along chosen isofibrations. -/
  preservesPullback {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) (h : K.isofibrations f) :
    PreservesLimit (cospan f g) (underlyingFunctor enriched)
  /-- The underlying functor preserves limits of countable isofibration towers. -/
  preservesTower (F : ℕᵒᵖ ⥤ C)
    (h : ∀ n, K.isofibrations (F.map (homOfLE (Nat.le_succ n)).op)) :
    PreservesLimit F (underlyingFunctor enriched)
  /-- The image of the chosen simplicial cotensor evaluation is universal. -/
  preservesCotensor (W : SSet.{v}) (X : C) (Y : D) :
    IsIso (cotensorComparison
      ((K.cotensor W X).eval ≫ enriched.map (K.cotensor W X).obj X) Y)

namespace CosmologicalFunctor

variable {K : InfinityCosmos C} {L : InfinityCosmos D}

/-- Package the image of the chosen evaluation as a cotensor in the target. -/
def mapCotensor (F : CosmologicalFunctor K L) (W : SSet.{v}) (X : C) :
    SimplicialCotensor W (F.enriched.obj X) where
  obj := F.enriched.obj (K.cotensor W X).obj
  eval := (K.cotensor W X).eval ≫ F.enriched.map (K.cotensor W X).obj X
  isIso_comparison := F.preservesCotensor W X

/-- When the image diagram admits a conical limit, the preserved limiting
cone remains limiting after applying each target simplicial representable. -/
noncomputable def isLimit_representable_mapCone {J : Type j} [Category.{k} J] {A : J ⥤ C} {c : Cone A}
    (F : CosmologicalFunctor K L) [PreservesLimit A (underlyingFunctor F.enriched)]
    [HasConicalLimit SSet.{v} (A ⋙ underlyingFunctor F.enriched)] (hc : IsLimit c) (Y : D) :
    IsLimit ((eCoyoneda SSet.{v} Y).mapCone ((underlyingFunctor F.enriched).mapCone c)) :=
  isLimitOfPreserves _ (isLimitOfPreserves _ hc)

end CosmologicalFunctor
end LeanFormalizations
