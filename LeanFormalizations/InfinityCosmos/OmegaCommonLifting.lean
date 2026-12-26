module

public import LeanFormalizations.InfinityCosmos.TransposeCommonFace
import all LeanFormalizations.InfinityCosmos.TransposeCommonFace
public import LeanFormalizations.InfinityCosmos.CounitPairEquivalence
public import LeanFormalizations.InfinityCosmos.FiniteCommonPullback
import all LeanFormalizations.InfinityCosmos.JointTetrahedronFamilies
import all LeanFormalizations.InfinityCosmos.AdjunctionHornFamilies
import all LeanFormalizations.InfinityCosmos.PrescribedTrianglePaths
import all LeanFormalizations.Quasicategories.TrianglePrismGluing
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# The common face when the right triangle varies

Restrict the span at ε along q in [A2 §3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#3-comparing-the-next-path).
This gives precisely the family of first tetrahedra. If both triangle
identities of *Elements* Definition 2.1.1 hold, its 013 projection lifts
against all monomorphisms. The right triangle is free to move.
-/

public section

open CategoryTheory SimplicialCategory SSet HomotopicalAlgebra Limits MorphismProperty
open MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage

open HomotopyTwoCategory Quasicategories PrescribedTriangle TrianglePrism
open JointTetrahedron JointTetrahedron.Relative HornFamilies

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
local notation "V" => SimplicialCategory.homEquiv'
variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]

local notation "Q" => sHom Y Y
local notation "R" => rightSpace f g η ε
local notation "O" => omegaSide f g η ε
local notation "N" => Transpose.AtCounit.toPairs f g η ε
local notation "H" => TransposeCommonFace.hornFamily f g η ε
local notation "P" => TransposeCommonFace.projection f g η ε
local notation "U" => TransposeCommonFace.full f g η ε

private theorem restriction {T Z : SSet.{v}} (h : T ⟶ extensionCore Λ[3, 2] Z)
    (i : Δ[2] ⟶ (Λ[3, 2] : SSet)) :
    i ▷ T ≫ uncurry (h ≫ underlying Λ[3, 2] Z) =
      uncurry ((h ≫ extensionCoreRestriction i Z) ≫ underlying Δ[2] Z) := by
  rw [Category.assoc, underlying, extensionCoreRestriction, equivalenceCoreMap_ι,
    ← Category.assoc, uncurry_pre_app]

private theorem constant {T Z : SSet.{v}} (d : Δ[2] ⟶ Z) :
    uncurry ((stdSimplex.isTerminalObj₀.from T ≫ point _ _ d) ≫ underlying Δ[2] Z) =
      fst _ T ≫ d := by
  rw [Category.assoc, underlying, point_ι, stdSimplex.isTerminalObj₀.hom_ext
    (stdSimplex.isTerminalObj₀.from T) (SSet.const (stdSimplex.obj₀Equiv.symm 0)),
    uncurry_functionSpaceDiagramPoint]

/-- Equality of the entire horn families, including both fixed faces. -/
theorem q_horn :
    N ≫ curry H = omegaFamily f g η ε ≫ underlying Λ[3, 2] Q := by
  obtain ⟨a, b, c⟩ := TransposeCommonFace.faces f g η ε N
  obtain ⟨u, w⟩ := Transpose.AtCounit.diagrams f g η ε (𝟙 R)
  rw [Category.id_comp, Category.id_comp] at u
  rw [Category.id_comp] at w
  have h := omega_spec f g η ε
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry]
  apply transpose.injective
  apply horn.hom_ext'
  intro i hi
  rw [← transpose_pre, ← transpose_pre, restriction]
  apply congrArg transpose
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 3 := by revert i; decide
  · rw [a, h.square, constant]
  · rw [b, h.unitSide, constant]
    exact w
  · rw [c, h.lower, TransposeCommonFace.lower, Category.assoc, u,
      Category.assoc, underlying, extensionCorePostcomp, equivalenceCoreMap_ι,
      ← Category.assoc, uncurry_natural_right]

local notation "Z" => omegaSpace f g η ε
local notation "d" => wholeMap O ≫ underlying Δ[3] Q
local notation "p" => parameter O

private theorem q_square :
    IsPullback d p ((pre (horn 3 2).ι).app Q) (N ≫ curry H) := by
  rw [q_horn]
  exact prescribed_square (horn 3 2).ι (omegaFamily f g η ε) JointTetrahedron.horn_vertices

/-- View the actual ω extension as a pair and a tetrahedron at q. -/
def qLift : Z ⟶ TransposeCommonFace.space f g η ε :=
  pullback.lift d (p ≫ N) (by rw [(q_square f g η ε).w, Category.assoc p])

local notation "J" => qLift f g η ε

@[reassoc] theorem qLift_whole : J ≫ U = d := pullback.lift_fst _ _ _
@[reassoc] theorem qLift_projection : J ≫ P = p ≫ N := pullback.lift_snd _ _ _

/-- Restriction along the whole q family. -/
theorem q_pullback : IsPullback J p P N := by
  refine IsPullback.of_right ?_ (qLift_projection f g η ε) (IsPullback.of_hasPullback _ _)
  change IsPullback (J ≫ U) p _ _
  rw [qLift_whole]
  exact q_square f g η ε

theorem qLift_diagram {K : SSet.{v}} (a : K ⟶ Z) :
    TransposeCommonFace.family f g η ε (a ≫ J) =
      uncurry (a ≫ wholeMap O ≫ underlying Δ[3] Q) := by
  rw [TransposeCommonFace.family, Category.assoc, qLift_whole]

/-- The common triangle is unchanged. -/
theorem qLift_missing :
    J ≫ TransposeCommonFace.missing f g η ε = omegaFace f g η ε := by
  apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  apply (cancel_mono (underlying Δ[2] Q)).mp
  let r := rim (doubleWhisker f g η) (counitDiagonal f g ε) ε
  change ((J ≫ _) ≫ triangle r) ≫ _ = (commonMap O ≫ triangle r) ≫ _
  apply uncurry_injective
  rw [Category.assoc J, Category.assoc J, Category.assoc, ← TransposeCommonFace.missing_family,
    commonMap_triangle, Category.assoc, underlying, extensionCoreRestriction, equivalenceCoreMap_ι,
    ← Category.assoc, uncurry_pre_app]
  change stdSimplex.δ 2 ▷ Z ≫ uncurry (J ≫ U) = _
  rw [qLift_whole]

private theorem horn_trivial {B W : SSet.{v}} [W.Quasicategory]
    (h : B ⟶ extensionCore Λ[3, 2] W) :
    (monomorphisms SSet.{v}).rlp (pullback.snd (extensionCoreRestriction (horn 3 2).ι W) h) := by
  have he := (innerAnodyneExtensions.horn_ι (n := 3) (i := 2)
    (by decide) (by decide)).categoricalEquivalence
  exact (monomorphisms SSet.{v}).rlp.of_isPullback (IsPullback.of_hasPullback _ _)
    (rlp_monomorphisms_equivalenceCoreMap_of_categoricalEquivalences
      (quasicategoryIsofibrations_pre_of_mono (horn 3 2).ι W)
      ((categoricalEquivalences_iff_pre _).1 he W))

private theorem domain_kan {B W : SSet.{v}} [W.KanComplex] (m : B ⟶ W)
    (h : (monomorphisms SSet.{v}).rlp m) : B.KanComplex := by
  let : Fibration m := (modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ h)
  exact isFibrant_of_fibration m

local notation "M" => TransposeCommonFace.missing f g η ε
local notation "r" => rim (doubleWhisker f g η) (counitDiagonal f g ε) ε

variable (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
include α β

theorem qLift_equivalence : HasSimplicialHomotopyInverse J := by
  let := kanComplex_rightSpace f g η ε
  let := Transpose.Pairs.kan_pairs f g η ε ε
  have h : (monomorphisms SSet.{v}).rlp p := horn_trivial (O).hornMap
  have l := TransposeCommonFace.trivial_projection f g η ε
  let := domain_kan p h
  let := domain_kan P l
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms p h)
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms P l)
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (Transpose.AtCounit.equivalence f g η ε α β)
  let : IsIso (toKanHomotopyCategory.map J ≫ toKanHomotopyCategory.map P) := by
    rw [← Functor.map_comp, qLift_projection, Functor.map_comp]
    infer_instance
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (IsIso.of_isIso_comp_right (toKanHomotopyCategory.map J) (toKanHomotopyCategory.map P))

/-- Under both triangle laws extend the entire (α, ω) diagram over
a given family of μ, relative to every simplicial subfamily. -/
theorem trivial_omegaFace : (monomorphisms SSet.{v}).rlp (omegaFace f g η ε) := by
  let := kanComplex_rightSpace f g η ε
  let := kan_middle r
  let := domain_kan p (horn_trivial (O).hornMap)
  have h := TransposeCommonFace.trivial_missing f g η ε
  let := domain_kan M h
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (qLift_equivalence f g η ε α β)
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms M h)
  have hi : HasSimplicialHomotopyInverse (omegaFace f g η ε) := by
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    rw [← qLift_missing, Functor.map_comp]
    infer_instance
  let := fibration_omegaFace f g η ε
  obtain ⟨i, ⟨a⟩, ⟨b⟩⟩ := hi
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse _ i a b

variable [Quasicategory (sHom X Y)]

/-- Keep only β. The extension is allowed to change α outside the
prescribed subfamily. No simultaneous filler for the two witnesses
used to establish the hypotheses is required. -/
theorem trivial_leftProjection :
    (monomorphisms SSet.{v}).rlp
      (projection f g η ε ≫ CartesianMonoidalCategory.fst _ _) := by
  rw [← toTau_parameter]
  exact (monomorphisms SSet.{v}).rlp.comp_mem _ _
    ((monomorphisms SSet.{v}).rlp.of_isPullback (commonPullback f g η ε)
      (trivial_omegaFace f g η ε α β))
    (horn_trivial (tauSide f g η ε).hornMap)

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage
