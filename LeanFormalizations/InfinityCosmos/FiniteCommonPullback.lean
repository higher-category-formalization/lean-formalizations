module

public import LeanFormalizations.InfinityCosmos.FiniteAdjunctionSpace

/-!
# Separating the two sides of the finite adjunction restriction

In [A2 §§1–3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md)
keep f, g and both edges fixed as in *Elements* Definition 2.1.1.
Allow the two triangles to vary independently. Each side maps by a Kan
fibration to the same space of 013 triangles. Their strict pullback is
the existing finite stage with its two whole tetrahedra.
-/

public section

open CategoryTheory MonoidalCategory SimplicialCategory SSet HomotopicalAlgebra Limits
open CartesianMonoidalCategory (fst snd lift lift_snd lift_fst)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.Quasicategories.JointTetrahedron.Relative

open PrescribedTriangle
noncomputable section

variable {T Q : SSet.{v}} {r : (∂Δ[2] : SSet) ⟶ Q}


/-- Forget the parameter on a triangle whose rim does not vary. -/
def forgetParameter (T : SSet.{v}) (r : (∂Δ[2] : SSet) ⟶ Q) :
    prescribedExtensions (boundary 2).ι (stdSimplex.isTerminalObj₀.from T ≫ point _ _ r) ⟶
      middle r :=
  pullback.lift (pullback.fst _ _) (stdSimplex.isTerminalObj₀.from _) (by
    rw [pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ point _ _ r) (stdSimplex.isTerminalObj₀.hom_ext _ _))

theorem forget_square (T : SSet.{v}) (r : (∂Δ[2] : SSet) ⟶ Q) :
    IsPullback (forgetParameter T r)
      (pullback.snd (extensionCoreRestriction (boundary 2).ι Q)
        (stdSimplex.isTerminalObj₀.from T ≫ point _ _ r))
      (pullback.snd (extensionCoreRestriction (boundary 2).ι Q) (point _ _ r))
      (stdSimplex.isTerminalObj₀.from T) := by
  refine IsPullback.of_right ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (IsPullback.of_hasPullback _ _)
  rw [forgetParameter, pullback.lift_fst]
  exact IsPullback.of_hasPullback _ _

variable (s : Horn (stdSimplex.isTerminalObj₀.from T ≫ point ∂Δ[2] Q r))

/-- The common triangle, allowing the horn parameter to move. -/
abbrev commonMap := faceMap s ≫ forgetParameter T r

@[reassoc] theorem commonMap_triangle :
    commonMap s ≫ triangle r =
      wholeMap s ≫ extensionCoreRestriction (stdSimplex.δ (2 : Fin 4)) Q := by
  rw [commonMap, Category.assoc, forgetParameter, triangle, pullback.lift_fst]
  exact faceMap_baseFace s

theorem fibration_commonMap [Q.Quasicategory] [T.KanComplex] : Fibration (commonMap s) := by
  have h : Fibration (stdSimplex.isTerminalObj₀.from T) :=
    (isFibrant_iff_of_isTerminal _ stdSimplex.isTerminalObj₀).mp inferInstance
  let : Fibration (forgetParameter T r) :=
    (modelCategoryQuillen.fibration_iff _).2
      (modelCategoryQuillen.J.rlp.of_isPullback (forget_square T r).flip
        ((modelCategoryQuillen.fibration_iff _).1 h))
  let := fibration_faceMap s
  unfold commonMap
  infer_instance

end

end LeanFormalizations.Quasicategories.JointTetrahedron.Relative

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage

open HomotopyTwoCategory Quasicategories
open JointTetrahedron PrescribedTriangle HornFamilies JointTetrahedron.Relative

noncomputable section

local notation "V" => SimplicialCategory.homEquiv'

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))

local notation "L" => leftSpace f g η ε
local notation "R" => rightSpace f g η ε
local notation "D" => rim (doubleWhisker f g η) (counitDiagonal f g ε) ε
local notation "Q" => sHom Y Y

variable [Quasicategory (sHom Y X)]

abbrev omegaSide : Horn (stdSimplex.isTerminalObj₀.from R ≫ point _ _ D) :=
  ⟨omegaFamily f g η ε, (omega_spec f g η ε).boundary⟩

abbrev omegaSpace := prescribedExtensions (horn 3 2).ι (omegaFamily f g η ε)
abbrev omegaFace := commonMap (omegaSide f g η ε)

theorem fibration_omegaFace [Quasicategory (sHom Y Y)] : Fibration (omegaFace f g η ε) := by
  let := kanComplex_rightSpace f g η ε
  exact fibration_commonMap _

variable [Quasicategory (sHom X Y)]

abbrev tauSide : Horn (stdSimplex.isTerminalObj₀.from L ≫ point _ _ D) :=
  ⟨tauFamily f g η ε, (tau_spec f g η ε).boundary⟩

abbrev tauSpace := prescribedExtensions (horn 3 2).ι (tauFamily f g η ε)
abbrev tauFace := commonMap (tauSide f g η ε)

omit [Quasicategory (sHom Y X)] in
theorem fibration_tauFace [Quasicategory (sHom Y Y)] : Fibration (tauFace f g η ε) := by
  let := kanComplex_leftSpace f g η ε
  exact fibration_commonMap _

local notation "O" => omegaSide f g η ε
local notation "U" => tauSide f g η ε
local notation "P" => projection f g η ε
local notation "A" => firstDiagram f g η ε
local notation "B" => secondDiagram f g η ε
local notation "Z" => spaceOverTriangles f g η ε

private theorem conditions :
    A ≫ extensionCoreRestriction (horn 3 2).ι Q = P ≫ snd L R ≫ (O).hornMap ∧
    B ≫ extensionCoreRestriction (horn 3 2).ι Q = P ≫ fst L R ≫ (U).hornMap ∧
    A ≫ extensionCoreRestriction (stdSimplex.δ (2 : Fin 4)) Q =
      B ≫ extensionCoreRestriction (stdSimplex.δ (2 : Fin 4)) Q :=
  (solution_iff (omegaInput f g η ε) (tauInput f g η ε) P A B).mp
    ⟨𝟙 Z, Category.id_comp _, Category.id_comp _, Category.id_comp _⟩

/-- Keep the independently varying α and the first tetrahedron. -/
def toOmega : Z ⟶ omegaSpace f g η ε :=
  pullback.lift A (P ≫ snd L R) ((conditions f g η ε).1.trans (Category.assoc _ _ _).symm)

/-- Keep the independently varying β and the second tetrahedron. -/
def toTau : Z ⟶ tauSpace f g η ε :=
  pullback.lift B (P ≫ fst L R) ((conditions f g η ε).2.1.trans (Category.assoc _ _ _).symm)

local notation "a₀" => toOmega f g η ε
local notation "a₁" => toTau f g η ε

@[reassoc] theorem toOmega_diagram : a₀ ≫ wholeMap O = A := pullback.lift_fst _ _ _
@[reassoc] theorem toTau_diagram : a₁ ≫ wholeMap U = B := pullback.lift_fst _ _ _
@[reassoc] theorem toOmega_parameter : a₀ ≫ parameter O = P ≫ snd L R := pullback.lift_snd _ _ _
@[reassoc] theorem toTau_parameter : a₁ ≫ parameter U = P ≫ fst L R := pullback.lift_snd _ _ _

/-- Matching only the 013 triangles suffices, with no further relation
between the two independently varying triangular witnesses. -/
theorem commonPullback :
    IsPullback a₀ a₁ (omegaFace f g η ε) (tauFace f g η ε) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    change (a₀ ≫ commonMap O) ≫ triangle D = (a₁ ≫ commonMap U) ≫ triangle D
    rw [Category.assoc a₀, Category.assoc a₁, commonMap_triangle, commonMap_triangle,
      ← Category.assoc, ← Category.assoc a₁, toOmega_diagram, toTau_diagram]
    exact (conditions f g η ε).2.2
  · intro W x y e d
    apply Relative.ext (omegaInput f g η ε) (tauInput f g η ε)
    · change x ≫ P = y ≫ P
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc x, Category.assoc y, ← toTau_parameter, ← Category.assoc,
          ← Category.assoc y, d]
      · rw [Category.assoc x, Category.assoc y, ← toOmega_parameter, ← Category.assoc,
          ← Category.assoc y, e]
    · change x ≫ A = y ≫ A
      rw [← toOmega_diagram, ← Category.assoc, ← Category.assoc y, e]
    · change x ≫ B = y ≫ B
      rw [← toTau_diagram, ← Category.assoc, ← Category.assoc y, d]
  · intro W x y e
    let k := lift (y ≫ parameter U) (x ≫ parameter O)
    have hx : (x ≫ wholeMap O) ≫ extensionCoreRestriction (horn 3 2).ι Q =
        k ≫ snd L R ≫ (O).hornMap := by
      rw [Category.assoc, wholeMap, pullback.condition, ← Category.assoc k, lift_snd,
        Category.assoc]
    have hy : (y ≫ wholeMap U) ≫ extensionCoreRestriction (horn 3 2).ι Q =
        k ≫ fst L R ≫ (U).hornMap := by
      rw [Category.assoc, wholeMap, pullback.condition, ← Category.assoc k, lift_fst,
        Category.assoc]
    have h := congrArg (· ≫ triangle D) e
    rw [omegaFace, tauFace, Category.assoc x, Category.assoc y, commonMap_triangle,
      commonMap_triangle, ← Category.assoc, ← Category.assoc y] at h
    obtain ⟨z, hz, zl, zr⟩ := (solution_iff (omegaInput f g η ε) (tauInput f g η ε) k
      (x ≫ wholeMap O) (y ≫ wholeMap U)).mpr ⟨hx, hy, h⟩
    change z ≫ P = k at hz
    refine ⟨z, pullback.hom_ext ?_ ?_, pullback.hom_ext ?_ ?_⟩
    · change (z ≫ a₀) ≫ wholeMap O = _
      rw [Category.assoc, toOmega_diagram]
      exact zl
    · change (z ≫ a₀) ≫ parameter O = _
      rw [Category.assoc, toOmega_parameter, ← Category.assoc, hz, lift_snd]
    · change (z ≫ a₁) ≫ wholeMap U = _
      rw [Category.assoc, toTau_diagram]
      exact zr
    · change (z ≫ a₁) ≫ parameter U = _
      rw [Category.assoc, toTau_parameter, ← Category.assoc, hz, lift_fst]

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage
