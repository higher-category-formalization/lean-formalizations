module

public import RiehlVerity.InfinityCosmos.DiagramLimits
public import RiehlVerity.InfinityCosmos.InternalFullyFaithfulReflection
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# The colimit square of a left adjoint

Riehl–Verity, *Elements*, [Exercise 2.4.i][exercise]. A colimit functor
is a left adjoint to the constant diagram functor. Thus both sides of
the proposed square are composite left adjoints. Their right adjoints
agree by naturality of the diagonal at the original right adjoint.
Conjugating that equality gives a single invertible 2-cell on the
diagram object for each of the two [indexing conventions][shapes].

For an internal shape the fixed-exponent enriched functor gives the
power adjunction of [Proposition 2.1.7(iv)][power].

[exercise]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=76
[shapes]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=64
[power]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=56

Uses Mathlib's [composition and mapping of bicategorical adjunctions][adj]
by Yuma Mizuno and Fernando Chu and [conjugation of isomorphisms][mates]
by Yuma Mizuno and Joël Riou, under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).

[adj]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L161-L166
[mates]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean#L609-L623
-/

@[expose] public section

open CategoryTheory Limits SimplicialCategory Bicategory

universe u v

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {A B : C}

namespace DiagramLimits

variable {K : InfinityCosmos C} {J : SSet.{v}} {f : of B ⟶ of A} {r : of A ⟶ of B}
    {b : diagrams K J B ⟶ of B} {a : diagrams K J A ⟶ of A}
    (L : Bicategory.Adjunction f r)
    (LB : Bicategory.Adjunction b (constant K J B))
    (LA : Bicategory.Adjunction a (constant K J A))

/-- The square for the actual simplicial cotensor and any chosen colimit functors. -/
def colimitComparison : b ≫ f ≅ (SimplicialCotensor.action (K.cotensor J)).map f ≫ a :=
  (conjugateIsoEquiv ((SimplicialCotensor.adjunction (K.cotensor J) L).comp LA)
    (LB.comp L)).symm (eqToIso (SimplicialCotensor.diagonal_map (K.cotensor J) r))

/-- The conjugate is the original diagonal comparison at r. -/
theorem colimitComparison_conjugate :
    conjugateIsoEquiv ((SimplicialCotensor.adjunction (K.cotensor J) L).comp LA) (LB.comp L)
      (colimitComparison L LB LA) =
        eqToIso (SimplicialCotensor.diagonal_map (K.cotensor J) r) :=
  Equiv.apply_symm_apply _ _

end DiagramLimits

namespace InternalDiagramRestriction

open InternalFullyFaithfulReflection

variable [HasBinaryProducts C] {K : InfinityCosmos C} (S : CartesianClosed K)
    {T : C} (hT : IsTerminal T) (J : C) {f : B ⟶ A} {r : A ⟶ B}
    (L : Bicategory.Adjunction (ofHom f) (ofHom r))

/-- Elements 2.1.7(iv). The enriched fixed-exponent action carries both
adjoints to the corresponding internal power maps. -/
def powerAdjunction : Bicategory.Adjunction (powerMap₂ S J f) (powerMap₂ S J r) :=
  (mapEnriched (S.fixedExponent J)).mapAdjunction L

variable {b : of (diagrams S J B) ⟶ of B} {a : of (diagrams S J A) ⟶ of A}
    (LB : Bicategory.Adjunction b (constant₂ S hT J B))
    (LA : Bicategory.Adjunction a (constant₂ S hT J A))

/-- The same square for diagrams indexed by an object of the cosmos. -/
def colimitComparison : b ≫ ofHom f ≅ powerMap₂ S J f ≫ a :=
  (conjugateIsoEquiv ((powerAdjunction S J L).comp LA) (LB.comp L)).symm
    (eqToIso (constant_powerMap₂ S hT J r))

/-- Recover the comparison for the internal constant diagrams by conjugation. -/
theorem colimitComparison_conjugate :
    conjugateIsoEquiv ((powerAdjunction S J L).comp LA) (LB.comp L)
      (colimitComparison S hT J L LB LA) = eqToIso (constant_powerMap₂ S hT J r) :=
  Equiv.apply_symm_apply _ _

end InternalDiagramRestriction

end

end LeanFormalizations.InfinityCosmos
