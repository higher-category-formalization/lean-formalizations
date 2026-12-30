module

import RiehlVerity.InfinityCosmos.InitialUniversalDiagrams

open CategoryTheory CategoryTheory.Limits SimplicialCategory Bicategory

universe v u

namespace LeanFormalizations.InitialUniversalDiagramsTests

open InfinityCosmos HomotopyTwoCategory AbsoluteLifting InitialUniversalDiagrams

private theorem uniqueFiber {U V : Type*} {p : U → V} (hp : Function.Bijective p) (y : V) :
    ∃! x, p x = y := by
  obtain ⟨x, hx⟩ := hp.2 y
  exact ⟨x, hx, fun _ hz ↦ hp.1 (hz.trans hx.symm)⟩

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {T A X : C}
    (K : InfinityCosmos C) (hT : IsTerminal T) (i : T ⟶ A)
    (a : Bicategory.Adjunction (ofHom i) (ofHom (hT.from A)))

include a in
theorem literal :
    let δ := DiagramLimits.constant K (⊥_ SSet.{v}) A
    DiagramLimits.IsColimit K _ A (ofHom i ≫ δ) (ofHom i) (𝟙 _) :=
  emptyColimit K hT i a initialIsInitial _ _

include a in
theorem emptyFactor (d : of T ⟶ DiagramLimits.diagrams K (⊥_ SSet.{v}) A)
    (h : of X ⟶ of T) (f : of X ⟶ of A)
    (χ : h ≫ d ⟶ f ≫ DiagramLimits.constant K (⊥_ SSet.{v}) A) :
    ∃! ζ : h ≫ ofHom i ⟶ f, leftFactor
      (LeftLift.mk (ofHom i) (emptyCocone K i initialIsInitial d)) h f ζ = χ :=
  uniqueFiber
    ((isAbsKan_iff_bijective_leftFactor _).mp
      (initial_is_empty_colimit K hT i a initialIsInitial d) _ h f) χ

open InternalDiagramRestriction InternalAdjunctionInitialFinal

variable [HasBinaryProducts C] (S : CartesianClosed K)

theorem identityFactor (h : of X ⟶ of T) (f : of X ⟶ of A)
    (χ : f ≫ constant₂ S hT A A ⟶ h ≫ ofHom (identityDiagram S T A)) :
    ∃! ζ : f ⟶ h ≫ ofHom i, rightFactor
      (RightLift.mk (ofHom i) (identityCone hT i a S)) h f ζ = χ :=
  uniqueFiber
    ((isAbsKan_iff_bijective_rightFactor _).mp
      (initial_is_identity_limit hT i a S) _ h f) χ

theorem fixedCounit :
    ∃ e f, identityCone hT i a S =
      eqToHom e ≫ ofHom (identityDiagram S T A) ◁
        restrictTwoCell S A (f := hT.from A ≫ i) (g := 𝟙 A) a.counit ≫ eqToHom f :=
  cone_counit hT i a S

end LeanFormalizations.InitialUniversalDiagramsTests
