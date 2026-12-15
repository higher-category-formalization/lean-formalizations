module

public import LeanFormalizations.InfinityCosmos.AbsoluteLiftingReflection
public import LeanFormalizations.InfinityCosmos.CosmologicalAbsoluteRightLifting
public import LeanFormalizations.InfinityCosmos.CosmologicalAdjunctionTransportCore

/-!
# Reflect specified absolute liftings between cosmoi

The two bicategorical factor-map squares in `AbsoluteLiftingReflection` apply
to the actual homotopy 2-functor. Local full faithfulness reflects universality
at image probes; it does not create a new lift or a higher coherent witness.

For right liftings, this gives the converse to the existing preservation
theorem ([Riehl–Verity, *Elements of ∞-Category Theory*, Corollary 3.5.7](https://math.jhu.edu/~eriehl/elements.pdf#page=100))
under a cosmological biequivalence. Both directions use the same given 2-cell
and its literal image under the inverse compositor. No left preservation is asserted.
-/

public section

open CategoryTheory Bicategory SimplicialCategory
open scoped Bicategory

namespace LeanFormalizations.CosmologicalFunctor

open InfinityCosmos HomotopyTwoCategory AbsoluteLiftingReflection

universe v u w

noncomputable section

variable {E : Type u} {D : Type w} [Category.{v} E] [Category.{v} D]
  [SimplicialCategory E] [SimplicialCategory D]
  {K : InfinityCosmos E} {L : InfinityCosmos D} (F : CosmologicalFunctor K L)

local notation "H" => F.homotopyTwoFunctor

/-- Reflect the absolute property of the given right lifting, without any
assumption on the object function of the homotopy 2-functor. -/
theorem reflectRightLifting_isAbsKan
    (ff : ∀ X Y : HomotopyTwoCategory E, ((H).mapFunctor X Y).FullyFaithful)
    {A B C : HomotopyTwoCategory E} {f : B ⟶ A} {g : C ⟶ A} (t : RightLift f g)
    (ht : Nonempty (RightLift.IsAbsKan (mapRightLift (H).toPseudofunctor t))) :
    Nonempty (RightLift.IsAbsKan t) :=
  reflectAbsoluteRightLifting (H).toPseudofunctor ff t ht

/-- Reflect the absolute property of the given left lifting, with the
forward compositor on the target of its unit. -/
theorem reflectLeftLifting_isAbsKan
    (ff : ∀ X Y : HomotopyTwoCategory E, ((H).mapFunctor X Y).FullyFaithful)
    {A B C : HomotopyTwoCategory E} {f : B ⟶ A} {g : C ⟶ A} (t : LeftLift f g)
    (ht : Nonempty (LeftLift.IsAbsKan (mapLeftLift (H).toPseudofunctor t))) :
    Nonempty (LeftLift.IsAbsKan t) :=
  reflectAbsoluteLeftLifting (H).toPseudofunctor ff t ht

/-- A cosmological biequivalence preserves and reflects a specified right lift.
The two predicates involve the original cell and the exact cell used in
`mapRightLifting_isAbsKan`, not existentially chosen replacements. -/
theorem IsBiequivalence.mapRightLifting_isAbsKan_iff {F : CosmologicalFunctor K L}
    (hF : F.IsBiequivalence) {A B C : E} (f : B ⟶ A) (g : C ⟶ A) (r : C ⟶ B)
    (ρ : ofHom r ≫ ofHom f ⟶ ofHom g) :
    Nonempty (RightLift.IsAbsKan (RightLift.mk (ofHom r) ρ)) ↔
      Nonempty (RightLift.IsAbsKan
        (RightLift.mk (ofHom ((underlyingFunctor F.enriched).map r))
          (F.mapRightLiftingCell f g r ρ))) := by
  constructor
  · exact F.mapRightLifting_isAbsKan f g r ρ
  · intro h
    exact F.reflectRightLifting_isAbsKan hF.fullyFaithful_mapFunctor
      (RightLift.mk (ofHom r) ρ) h

end

end LeanFormalizations.CosmologicalFunctor
