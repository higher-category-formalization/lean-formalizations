module

public import LeanFormalizations.Quasicategories.ContravariantSliceExistence
public import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
public import LeanFormalizations.Quasicategories.FatJoinComparison
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
public import LeanFormalizations.Quasicategories.PointOvercategoryIdentityRightAnodyne
public import LeanFormalizations.Quasicategories.RepresentableYonedaMapping

/-!
# The representable fibrant replacement and the Yoneda map

Cisinski, *Higher Categories and Homotopical Algebra*, Corollary 4.2.10 and
Theorem 4.3.9. The point-to-representable morphism in the actual slice is a
trivial cofibration with fibrant target. Evaluating at that identity, then
applying the thin-to-fat fiber comparison, gives the canonical equivalence
from maps of representables to the strict mapping space.
-/

public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory
  MorphismProperty Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open RightFibrationCategory.Contravariant

/-- On each standard test simplex, the suffix cylinder collapse is the
cylinder part of the actual fat-to-thin join comparison with an appended point. -/
theorem fatJoinCylinderComparison_point_eq_suffix (n : ℕ) :
    fatJoinCylinderComparison (Δ[n] : SSet.{u}) Δ[0] =
      (β_ ((Δ[n] : SSet.{u}) ⊗ Δ[0]) Δ[1]).hom ≫
        ((Δ[1] : SSet.{u}) ◁ fst (Δ[n] : SSet.{u}) Δ[0]) ≫
          cylinderToSuffixPointJoin n := by
  let T := (Δ[n] : SSet.{u})
  let P := (Δ[0] : SSet.{u})
  let I := (Δ[1] : SSet.{u})
  let k := SimplexCategory.const ⦋n⦌ ⦋0⦌ 0
  have hT : stdSimplex.isTerminalObj₀.from T = stdSimplex.map k :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hP : stdSimplex.isTerminalObj₀.from P = 𝟙 P :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have color : cylinderToSuffixPointJoin n ≫ simplicialJoinColor T P = fst I T := by
    rw [simplicialJoinColor_eq, hT, hP, ← Category.assoc,
      ← cylinderToSuffixPointJoin_naturality k, Category.assoc,
      cylinderToSuffixPointJoin_zero_comp_std]
    simp [I, T]
  let c : (T ⊗ P) ⊗ I ⟶ simplicialJoin T P :=
    (β_ (T ⊗ P) I).hom ≫ (I ◁ fst T P) ≫ cylinderToSuffixPointJoin n
  have endpoint (i : Fin 2) :
      leftCylinderEndpoint i (T ⊗ P) ≫ (I ◁ fst T P) =
        fst T P ≫ leftCylinderEndpoint i T := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, I]
  have h₀ : SSet.ι₀ ≫ c = fst T P ≫ simplicialJoinInl T P := by
    dsimp only [c]
    rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint, ← Category.assoc,
      endpoint, Category.assoc, (cylinderToSuffixPointJoin_endpoints n).1]
  have h₁ : SSet.ι₁ ≫ c = snd T P ≫ simplicialJoinInr T P := by
    dsimp only [c]
    rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, ← Category.assoc,
      endpoint, Category.assoc, (cylinderToSuffixPointJoin_endpoints n).2, ← Category.assoc]
    exact congrArg (· ≫ simplicialJoinInr T P) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let j := fatJoin.desc (simplicialJoinInl T P) c (simplicialJoinInr T P) h₀ h₁
  have hj : j ≫ simplicialJoinColor T P = fatJoinProjection T P := by
    apply fatJoin.hom_ext
    · rw [← Category.assoc, fatJoin.inl_desc, simplicialJoinInl_color, fatJoinInl_projection,
        stdSimplex.δ_one_eq_const, SSet.comp_const]
    · rw [← Category.assoc, fatJoin.cylinder_desc, fatJoinCylinder_projection]
      dsimp only [c]
      rw [Category.assoc, Category.assoc, color]
      simp [I, T, P]
    · rw [← Category.assoc, fatJoin.inr_desc, simplicialJoinInr_color, fatJoinInr_projection,
        stdSimplex.δ_zero_eq_const, SSet.comp_const]
  have he : j = fatJoinComparison T P :=
    eq_fatJoinComparison (fatJoin.inl_desc _ _ _ _ _) (fatJoin.inr_desc _ _ _ _ _) hj
  have hc := congrArg (fatJoinCylinder T P ≫ ·) he
  rw [show fatJoinCylinder T P ≫ j = c from fatJoin.cylinder_desc _ _ _ _ _,
    fatJoinCylinder_comparison] at hc
  exact hc.symm

/-- The literal identity inclusion into the point overcategory is a trivial
cofibration with fibrant codomain in the constructed contravariant slice. -/
theorem pointOvercategoryIdentity_isContravariantFibrantReplacement
    {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) :
    letI := sliceModel C
    let q := leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
    let i : Over.mk (SSet.const x) ⟶ Over.mk q :=
      Over.homMk (SSet.const (pointOvercategoryIdentity x)) (pointOvercategoryIdentity_comp_projection x)
    trivialCofibrations (Over C) i ∧ IsFibrant (Over.mk q) := by
  let := sliceModel C
  let q := leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  let i : Over.mk (SSet.const x) ⟶ Over.mk q :=
    Over.homMk (SSet.const (pointOvercategoryIdentity x)) (pointOvercategoryIdentity_comp_projection x)
  have hr : RightFibrationCategory.sliceRightAnodyne C i :=
    rightAnodyneExtensions_pointOvercategoryIdentity x
  have : Mono i.left :=
    ((anodyneExtensions_iff_mono_and_isIso_toKanHomotopyCategory_map _).1
      (rightAnodyneExtensions_le_anodyneExtensions _ hr)).1
  have hc : Cofibration i := ((sliceModel_spec C).cof i).2 (Over.mono_of_mono_left i)
  have hw : WeakEquivalence i :=
    (weakEquivalence_iff i).2 ((sliceModel_spec C).rightAnodyne_le i hr)
  exact ⟨(mem_trivialCofibrations_iff i).2 ⟨hc, hw⟩,
    ((sliceModel_spec C).fibrant _).2 (rightFibrations_leftJoinExtensionsProjection _)⟩

/-- Cisinski 4.3.9 on the actual section map: evaluation at the identity
followed by the canonical comparison to the simultaneous endpoint fiber. -/
theorem hasSimplicialHomotopyInverse_representableRightMapToCylinderFiber
    {C : SSet.{u}} [C.Quasicategory] (x y : C _⦋0⦌) :
    HasSimplicialHomotopyInverse
      (representableRightMapEvaluation x y ≫ rightMappingSpaceToCylinderFiber x y) := by
  let : (representableRightMapSpace x y).KanComplex :=
    kanComplex_sectionSpace_right (rightFibrations_leftJoinExtensionsProjection _) _
  let := rightMappingSpace_kanComplex x y
  let := cylinderMappingFiber_kanComplex x y
  have : IsIso (toKanHomotopyCategory.map (representableRightMapEvaluation x y)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
        (rlp_monomorphisms_representableRightMapEvaluation x y))
  have : IsIso (toKanHomotopyCategory.map (rightMappingSpaceToCylinderFiber x y)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y)
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  rw [CategoryTheory.Functor.map_comp]
  infer_instance

end LeanFormalizations.Quasicategories
