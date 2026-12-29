module

import RiehlVerity.InfinityCosmos.PrecompositionAdjunction
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences

import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory Limits SimplicialCategory SSet

universe v u

namespace LeanFormalizations.PrecompositionAdjunctionTests

open InfinityCosmos HomotopyTwoCategory PrecompositionAdjunction

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C) (D : C)

set_option backward.isDefEq.respectTransparency false in
theorem vertical {X Y : C} {p q r : X ⟶ Y}
    (α : ofHom p ⟶ ofHom q) (β : ofHom q ⟶ ofHom r) :
    preCell K D (α ≫ β) = preCell K D α ≫ preCell K D β := by
  simp [preCell, Category.assoc]

theorem walking (Z : QCat.{0}) :
    let I : QCat.{0} := ⟨coherentIso, inferInstance⟩
    let T : QCat.{0} := ⟨⊤_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨innerFibrations.of_isIso _⟩⟩
    let p : I ⟶ T := ObjectProperty.homMk (terminal.from coherentIso)
    let Q := quasicategoryInfinityCosmos
    ∃ q : T ⟶ I,
      Nonempty (Bicategory.Adjunction (ofHom (pre Q Z q)) (ofHom (pre Q Z p))) ∧
      Nonempty (CategoryTheory.Adjunction
        (mapHomotopyCategory (eHomWhiskerRight SSet.{0} q Z))
        (mapHomotopyCategory (eHomWhiskerRight SSet.{0} p Z))) := by
  intro I T p Q
  have hp : IsRepresentableEquivalence p :=
    (QCat.categoricalEquivalences_iff_representable p).1
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
  let a := equivalenceOfRepresentableEquivalence Q hp
  exact ⟨a.inv, ⟨onFun Q Z (f := p) (g := a.inv) a.adj⟩,
    ⟨onHFun Q Z (f := p) (g := a.inv) a.adj⟩⟩

def weight {I J : SSet.{v}} {k : I ⟶ J} {r : J ⟶ I}
    (a : Bicategory.Adjunction (ofHom k) (ofHom r)) :
    Bicategory.Adjunction (DiagramLimits.restriction K D r) (DiagramLimits.restriction K D k) :=
  DiagramLimits.restrictionAdjunction K D a

def internal [HasBinaryProducts C] (S : K.CartesianClosed) {X Y : C} {p : X ⟶ Y} {q : Y ⟶ X}
    (a : Bicategory.Adjunction (ofHom p) (ofHom q)) :
    Bicategory.Adjunction (InternalDiagramRestriction.restriction₂ S D q)
      (InternalDiagramRestriction.restriction₂ S D p) :=
  InternalAdjunctionInitialFinal.restrictionAdjunction S D a

end

end LeanFormalizations.PrecompositionAdjunctionTests
