module

public import LeanFormalizations.InfinityCosmos.CosmologicalAbsoluteRightLifting
public import LeanFormalizations.InfinityCosmos.DiagramLimits
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Cosmological functors preserve specified limiting cones

Riehl–Verity, [*Elements of ∞-Category Theory* (2022), Definition 2.3.8, Remark 2.3.9,
and Corollary 3.5.7](https://math.jhu.edu/~eriehl/elements.pdf).
The actual cotensor comparison sends the mapped diagonal to the chosen
target diagonal. Given a limiting cone on a family, preserve its specified
right-lifting cell, whisker with the cotensor comparison and identify its
diagonal. The apex is the image of the original apex. No new limit,
right adjoint or higher witness is chosen.

This uses Mathlib's bicategory coherence tactic (Apache-2.0; see Mathlib's
source for attribution). No external proof code is copied.
-/

@[expose] public section

open CategoryTheory Bicategory Enriched SimplicialCategory
open scoped Bicategory Simplicial

universe v u w w₀

namespace LeanFormalizations.CosmologicalFunctor

open InfinityCosmos HomotopyTwoCategory DiagramLimits AbsoluteLifting

noncomputable section

private theorem isAbsKan_rightLift_postcompose
    {M : Type u} [Bicategory.{w₀,v} M] {A A' B C : M}
    {f : B ⟶ A} {g : C ⟶ A} (t : RightLift f g) (e : A ⟶ A')
    (ff : ∀ Y : M, (postcomp Y e).FullyFaithful)
    {f' : B ⟶ A'} (w : f ≫ e = f') (H : Nonempty (RightLift.IsAbsKan t)) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk t.lift
      (t.lift ◁ eqToHom w.symm ≫ (α_ t.lift f e).inv ≫ t.counit ▷ e))) := by
  subst f'
  simp only [eqToHom_refl, whiskerLeft_id, Category.id_comp]
  apply (isAbsKan_iff_bijective_rightFactor _).mpr
  intro X h k
  have eFactor :
      rightFactor (RightLift.mk t.lift ((α_ t.lift f e).inv ≫ t.counit ▷ e)) h k =
        (Iso.homCongr (α_ k f e) (α_ h g e)) ∘
          (postcomp X e).map ∘ rightFactor t h k := by
    funext β
    change β ▷ (f ≫ e) ≫ ((α_ h t.lift (f ≫ e)).hom ≫
        h ◁ ((α_ t.lift f e).inv ≫ t.counit ▷ e)) =
      (α_ k f e).inv ≫
        (β ▷ f ≫ ((α_ h t.lift f).hom ≫ h ◁ t.counit)) ▷ e ≫ (α_ h g e).hom
    bicategory
  rw [eFactor]
  exact (Equiv.bijective _).comp
    (((ff X).map_bijective (k ≫ f) (h ≫ g)).comp
      ((isAbsKan_iff_bijective_rightFactor t).mp H X h k))

variable {E : Type u} {D : Type w} [Category.{v} E] [Category.{v} D]
  [SimplicialCategory E] [SimplicialCategory D]
  {K : InfinityCosmos E} {L : InfinityCosmos D} (F : CosmologicalFunctor K L)
  (J : SSet.{v}) (A : E)

local notation "G" => underlyingFunctor F.enriched
local notation "e" => (ofHom (Iso.hom (F.cotensorIso J A)))

open MonoidalCategory in
set_option backward.isDefEq.respectTransparency false in
/-- Compatibility with the chosen constant-diagram map, as an equality of
native 1-cells rather than a comparison of existence predicates. -/
theorem mapConstant_cotensorIso :
    ofHom ((G).map (constant K J A)) ≫ e = constant L J (F.enriched.obj A) := by
  let U := L.cotensor J (F.enriched.obj A)
  change (G).map (K.cotensor J A).diagonal ≫ (F.cotensorIso J A).hom = U.diagonal
  apply (U.homEquiv (F.enriched.obj A)).injective
  rw [F.cotensorIso_homEquiv, SimplicialCotensor.homEquiv_apply,
    SimplicialCotensor.homEquiv_apply, eval_constant K J A,
    eval_constant L J (F.enriched.obj A), Category.assoc, F.enriched.map_id]

variable {P : E}

/-- The image family in the chosen target cotensor has the actual mapped
parameter object as its domain. -/
def mapLimitDiagram (d : of P ⟶ diagrams K J A) :
    of (F.enriched.obj P) ⟶ diagrams L J (F.enriched.obj A) :=
  ofHom ((G).map d) ≫ e

/-- The cone apex is the image of the specified apex, and the cone is the
actual image 2-cell whiskered by the cotensor comparison. The diagonal
equation and inverse associator are the needed endpoint transports. -/
def mapLimitCone {d : of P ⟶ diagrams K J A} {s : of P ⟶ of A}
    (ρ : s ≫ constant K J A ⟶ d) :
    ofHom ((G).map s) ≫ constant L J (F.enriched.obj A) ⟶ F.mapLimitDiagram J A d :=
  ofHom ((G).map s) ◁ eqToHom (F.mapConstant_cotensorIso J A).symm ≫
    (α_ (ofHom ((G).map s)) (ofHom ((G).map (constant K J A))) e).inv ≫
    F.mapRightLiftingCell (constant K J A) d s ρ ▷ e

/-- Preservation of this exact cone and apex over an arbitrary parameter. -/
theorem isLimit_mapLimitCone {d : of P ⟶ diagrams K J A}
    {s : of P ⟶ of A} {ρ : s ≫ constant K J A ⟶ d}
    (H : IsLimit K J A d s ρ) :
    IsLimit L J (F.enriched.obj A) (F.mapLimitDiagram J A d)
      (ofHom ((G).map s)) (F.mapLimitCone J A ρ) := by
  have ff (X : HomotopyTwoCategory D) : (postcomp X e).FullyFaithful := by
    let := isEquivalence_postcomp L
      (IsRepresentableEquivalence.of_isIso (F.cotensorIso J A).hom) X
    exact Functor.FullyFaithful.ofFullyFaithful _
  exact isAbsKan_rightLift_postcompose
    (RightLift.mk (ofHom ((G).map s)) (F.mapRightLiftingCell (constant K J A) d s ρ))
    e ff (F.mapConstant_cotensorIso J A)
    (F.mapRightLifting_isAbsKan (constant K J A) d s ρ H)

/-- The source identity family maps to the actual cotensor comparison,
not to the identity of the target cotensor before reindexing. -/
@[simp]
theorem mapLimitDiagram_id :
    F.mapLimitDiagram J A (𝟙 (diagrams K J A)) = e := by
  change (G).map (𝟙 (K.cotensor J A).obj) ≫ (F.cotensorIso J A).hom =
    (F.cotensorIso J A).hom
  exact (congrArg (fun k ↦ k ≫ (F.cotensorIso J A).hom) ((G).map_id _)).trans
    (Category.id_comp _)

end

end LeanFormalizations.CosmologicalFunctor
