module

public import LeanFormalizations.Quasicategories.Cofinality
public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import all LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.PointUndercategoryInitial
import LeanFormalizations.Quasicategories.PointOvercategoryFinal
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.UndercategoryLeftFibration
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# Quillen's Theorem A

HTT Theorem 4.1.3.1 and its dual. Factor the map by a right or left
fibration. The comma test is unchanged by the first factor by smooth
base change. On the second factor a further base change along the
identity object of the slice compares the comma object to a Kan fiber.
-/

open CategoryTheory Limits MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

public section

variable {A B C D : SSet.{u}}

/-- Weak contractibility means that the map to the point becomes an
isomorphism after Kan replacement and passage to homotopy classes. -/
@[expose] def IsWeaklyContractible (X : SSet.{u}) : Prop :=
  IsIso (toKanHomotopyCategory.map (terminal.from X))

private theorem weak_iff_of_map (f : A ⟶ B) (hf : IsIso (toKanHomotopyCategory.map f)) :
    IsWeaklyContractible A ↔ IsWeaklyContractible B := by
  unfold IsWeaklyContractible
  rw [show terminal.from A = f ≫ terminal.from B from terminal.hom_ext _ _,
    toKanHomotopyCategory.map_comp]
  exact ⟨fun _ ↦ IsIso.of_isIso_comp_left (toKanHomotopyCategory.map f) _, fun _ ↦ inferInstance⟩

private theorem weak_iff_of_anodyne {f : A ⟶ B} (hf : anodyneExtensions f) :
    IsWeaklyContractible A ↔ IsWeaklyContractible B :=
  weak_iff_of_map f (isIso_toKanHomotopyCategory_map_of_anodyneExtensions hf)

private theorem weak_iff_of_kan (A : SSet.{u}) [A.KanComplex] :
    IsWeaklyContractible A ↔ (monomorphisms SSet.{u}).rlp (terminal.from A) := by
  let : KanComplex (⊤_ SSet.{u}) := kanComplex_terminal
  unfold IsWeaklyContractible
  rw [isIso_toKanHomotopyCategory_map_iff_of_kan]
  constructor
  · rintro ⟨t, ⟨H⟩, ⟨K⟩⟩
    exact rlp_monomorphisms_of_fibration_of_homotopyInverse _ t H K
  · exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _

private theorem weak_fiber_of_trivial {p : C ⟶ D} (hp : (monomorphisms SSet.{u}).rlp p)
    (v : (Δ[0] : SSet.{u}) ⟶ D) [KanComplex (pullback p v)] :
    IsWeaklyContractible (pullback p v) := by
  apply (weak_iff_of_kan _).2
  let e := stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso terminalIsTerminal
  rw [show terminal.from (pullback p v) = pullback.snd p v ≫ e.hom from terminal.hom_ext _ _]
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
    ((monomorphisms SSet.{u}).rlp.of_isPullback (IsPullback.of_hasPullback p v) hp)
    (MorphismProperty.of_isIso _ _)

private theorem rightComma_iff_fiber [D.Quasicategory] {p : C ⟶ D}
    (hp : rightFibrations p) (d : D _⦋0⦌) :
    IsWeaklyContractible (pullback p (joinExtensionsProjection (SSet.const d : Δ[0] ⟶ D))) ↔
      IsWeaklyContractible (pullback p (SSet.const d : Δ[0] ⟶ D)) := by
  let v : (Δ[0] : SSet.{u}) ⟶ D := SSet.const d
  let q := joinExtensionsProjection v
  let a := (SSet.const (pointUndercategoryIdentity d) : (Δ[0] : SSet.{u}) ⟶ _)
  have ha : a ≫ q = v := by
    dsimp only [a, q, v]
    rw [SSet.const_comp, joinExtensionsProjection_app_identity]
  let j : Over.mk v ⟶ Over.mk q := Over.homMk a ha
  have hj : leftAnodyneExtensions j.left :=
    (isInitial_pointUndercategoryIdentity d).leftAnodyneExtensions_point
  have h : IsWeaklyContractible (pullback v p) ↔ IsWeaklyContractible (pullback q p) :=
    weak_iff_of_anodyne (leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyne_pullback_of_rightFibrations hp j hj))
  exact (weak_iff_of_map (pullbackSymmetry p q).hom inferInstance).trans
    (h.symm.trans (weak_iff_of_map (pullbackSymmetry v p).hom inferInstance))

private theorem rightComma_iff_factor [D.Quasicategory] (f : C ⟶ D)
    (F : MapFactorizationData rightAnodyneExtensions rightFibrations f) (d : D _⦋0⦌) :
    IsWeaklyContractible (pullback f (joinExtensionsProjection (SSet.const d : Δ[0] ⟶ D))) ↔
      IsWeaklyContractible (pullback F.p (SSet.const d : Δ[0] ⟶ D)) := by
  let q := joinExtensionsProjection (SSet.const d : Δ[0] ⟶ D)
  have hq : leftFibrations q := leftFibrations_joinExtensionsProjection _
  let j : Over.mk f ⟶ Over.mk F.p := Over.homMk F.i F.fac
  have h : IsWeaklyContractible (pullback f q) ↔ IsWeaklyContractible (pullback F.p q) :=
    weak_iff_of_anodyne (rightAnodyneExtensions_le_anodyneExtensions _ ((smoothMaps_of_leftFibrations hq) j F.hi))
  exact h.trans (rightComma_iff_fiber F.hp d)

/-- Quillen's Theorem A (HTT 4.1.3.1). Only the target must be a quasicategory. -/
theorem isRightCofinal_iff_weaklyContractible [D.Quasicategory] (f : C ⟶ D) :
    IsRightCofinal f ↔ ∀ d : D _⦋0⦌, IsWeaklyContractible
      (pullback f (joinExtensionsProjection (SSet.const d : Δ[0] ⟶ D))) := by
  let F := factorizationData rightAnodyneExtensions rightFibrations f
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  have kan (v : (Δ[0] : SSet.{u}) ⟶ D) : KanComplex (pullback F.p v) :=
    kanComplex_pullback_of_rightFibrations F.p F.hp v
  rw [isRightCofinal_iff_rlp_rightFactor f F]
  constructor
  · intro h d
    exact (rightComma_iff_factor f F d).2 (weak_fiber_of_trivial h _)
  · intro h
    apply rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers F.p F.hp
    intro v
    apply (weak_iff_of_kan _).1
    have e : v = SSet.const (SSet.yonedaEquiv v) :=
      SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
    rw [e]
    exact (rightComma_iff_factor f F _).1 (h _)

private theorem leftComma_iff_fiber [D.Quasicategory] {p : C ⟶ D}
    (hp : leftFibrations p) (d : D _⦋0⦌) :
    IsWeaklyContractible (pullback p (leftJoinExtensionsProjection (SSet.const d : Δ[0] ⟶ D))) ↔
      IsWeaklyContractible (pullback p (SSet.const d : Δ[0] ⟶ D)) := by
  let v : (Δ[0] : SSet.{u}) ⟶ D := SSet.const d
  let q := leftJoinExtensionsProjection v
  let a := (SSet.const (pointOvercategoryIdentity d) : (Δ[0] : SSet.{u}) ⟶ _)
  have ha : a ≫ q = v := by
    dsimp only [a, q, v]
    rw [SSet.const_comp, leftJoinExtensionsProjection_app_identity]
  let j : Over.mk v ⟶ Over.mk q := Over.homMk a ha
  have hj : rightAnodyneExtensions j.left :=
    (isFinal_pointOvercategoryIdentity d).rightAnodyneExtensions_point
  have h : IsWeaklyContractible (pullback v p) ↔ IsWeaklyContractible (pullback q p) :=
    weak_iff_of_anodyne (rightAnodyneExtensions_le_anodyneExtensions _ ((smoothMaps_of_leftFibrations hp) j hj))
  exact (weak_iff_of_map (pullbackSymmetry p q).hom inferInstance).trans
    (h.symm.trans (weak_iff_of_map (pullbackSymmetry v p).hom inferInstance))

private theorem leftComma_iff_factor [D.Quasicategory] (f : C ⟶ D)
    (F : MapFactorizationData leftAnodyneExtensions leftFibrations f) (d : D _⦋0⦌) :
    IsWeaklyContractible (pullback f (leftJoinExtensionsProjection (SSet.const d : Δ[0] ⟶ D))) ↔
      IsWeaklyContractible (pullback F.p (SSet.const d : Δ[0] ⟶ D)) := by
  let q := leftJoinExtensionsProjection (SSet.const d : Δ[0] ⟶ D)
  have hq : rightFibrations q := rightFibrations_leftJoinExtensionsProjection _
  let j : Over.mk f ⟶ Over.mk F.p := Over.homMk F.i F.fac
  have h : IsWeaklyContractible (pullback f q) ↔ IsWeaklyContractible (pullback F.p q) :=
    weak_iff_of_anodyne (leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyne_pullback_of_rightFibrations hq j F.hi))
  exact h.trans (leftComma_iff_fiber F.hp d)

/-- Dual of Quillen's Theorem A. Only the target must be a quasicategory. -/
theorem isLeftCofinal_iff_weaklyContractible [D.Quasicategory] (f : C ⟶ D) :
    IsLeftCofinal f ↔ ∀ d : D _⦋0⦌, IsWeaklyContractible
      (pullback f (leftJoinExtensionsProjection (SSet.const d : Δ[0] ⟶ D))) := by
  let F := factorizationData leftAnodyneExtensions leftFibrations f
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  have kan (v : (Δ[0] : SSet.{u}) ⟶ D) : KanComplex (pullback F.p v) :=
    kanComplex_pullback_of_leftFibrations F.p F.hp v
  rw [isLeftCofinal_iff_rlp_leftFactor f F]
  constructor
  · intro h d
    exact (leftComma_iff_factor f F d).2 (weak_fiber_of_trivial h _)
  · intro h
    apply rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers F.p F.hp
    intro v
    apply (weak_iff_of_kan _).1
    have e : v = SSet.const (SSet.yonedaEquiv v) :=
      SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
    rw [e]
    exact (leftComma_iff_factor f F _).1 (h _)

end

end LeanFormalizations.Quasicategories
