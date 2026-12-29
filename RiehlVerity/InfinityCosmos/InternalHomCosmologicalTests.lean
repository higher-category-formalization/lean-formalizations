module

import RiehlVerity.InfinityCosmos.InternalHomCosmological
import RiehlVerity.InfinityCosmos.CosmologicalGenericArrow

open CategoryTheory Enriched Limits SimplicialCategory SSet MonoidalCategory
open scoped Simplicial

universe v u

namespace LeanFormalizations.InternalHomCosmologicalTests

open InfinityCosmos SimplicialExponential

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasBinaryProducts C]
    {K : InfinityCosmos C} (S : InfinityCosmos.CartesianClosed K)
    {T A B : C} (hT : IsTerminal T)

/-- A map A → B curried at the terminal parameter recovers exactly the original vertex. -/
private theorem vertex (f : A ⟶ B) :
    vertexEquiv (S.underlyingHomIso hT A B)
      (((S.exponential A B).homEquiv T).symm (prod.snd ≫ f)) = f := by
  let p := ((S.exponential A B).homEquiv T).symm (prod.snd ≫ f)
  apply (eHomEquiv SSet.{v}).injective
  change eHomEquiv SSet.{v} ((eHomEquiv SSet.{v}).symm
    (𝟙 _ ≫ eHomEquiv SSet.{v} p ≫ (S.underlyingHomIso hT A B).hom)) = _
  rw [Equiv.apply_symm_apply, Category.id_comp]
  apply (cancel_mono (precomposeIso (CartesianClosed.terminalProduct hT A) B).hom).mp
  change (_ ≫ _) ≫ eHomWhiskerRight SSet.{v} (prod.snd : T ⨯ A ⟶ A) B =
    _ ≫ eHomWhiskerRight SSet.{v} (prod.snd : T ⨯ A ⟶ A) B
  rw [Category.assoc, S.underlyingHomIso_snd]
  have hp : (S.exponential A B).homEquiv T p = prod.snd ≫ f := Equiv.apply_symm_apply _ _
  have h := congrArg (eHomEquiv SSet.{v}) hp
  change eHomEquiv SSet.{v} ((eHomEquiv SSet.{v}).symm
    (𝟙 _ ≫ eHomEquiv SSet.{v} p ≫ ((S.exponential A B).homIso T).hom)) = _ at h
  rw [Equiv.apply_symm_apply, Category.id_comp] at h
  rw [h, eHomWhiskerRight, eHomEquiv_comp, leftUnitor_inv_comp_tensorHom_assoc]

private abbrev Q := InfinityCosmos.CartesianClosed.quasicategory.{u}

private theorem nativeMap (X : QCat.{u}) {Y Z : QCat.{u}} (g : Y ⟶ Z) :
    ((underlyingFunctor (Q.fixedExponentCosmological X).enriched).map g).hom =
      (ihom X.obj).map g.hom :=
  quasicategory_fixedExponent_map_hom X g

private theorem nativeIdentity (X : QCat.{u}) :
    vertexEquiv (Q.underlyingHomIso terminalIsTerminal X X)
      (((Q.exponential X X).homEquiv (⊤_ QCat)).symm prod.snd) = 𝟙 X := by
  have h := vertex Q terminalIsTerminal (𝟙 X)
  exact (congrArg (fun f ↦ vertexEquiv (Q.underlyingHomIso terminalIsTerminal X X)
    (((Q.exponential X X).homEquiv (⊤_ QCat)).symm f))
      (Category.comp_id (prod.snd : (⊤_ QCat) ⨯ X ⟶ X)).symm).trans h

private theorem exchange (X Y : QCat.{u}) (W : SSet.{u}) :
    Nonempty ((Q.exponential X (quasicategoryInfinityCosmos.cotensor W Y).obj).obj ≅
      (quasicategoryInfinityCosmos.cotensor W (Q.exponential X Y).obj).obj) :=
  ⟨(Q.fixedExponentCosmological X).cotensorIso W Y⟩

end

end LeanFormalizations.InternalHomCosmologicalTests
