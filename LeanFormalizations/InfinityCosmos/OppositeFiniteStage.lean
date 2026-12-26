module

public import LeanFormalizations.InfinityCosmos.OppositeAdjunctionFamilies
public import LeanFormalizations.InfinityCosmos.FiniteAdjunctionSpace
import all LeanFormalizations.InfinityCosmos.AdjunctionHornFamilies
import all LeanFormalizations.InfinityCosmos.OppositeAdjunctionFamilies
import all LeanFormalizations.InfinityCosmos.AdjunctionTriangleSpaces
import all LeanFormalizations.InfinityCosmos.PrescribedAdjunctionFillers

/-!
# The finite stage in the enriched opposite

Exchange the adjoints as in *Elements* Definition 1.4.1, Digression 1.4.2
and Definition 2.1.1. The reversal of 1-cells exchanges the two whole
[A2 §1](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md)
horn families. The units, counits and the parameter simplicial sets retain
their direction. Base change and symmetry exchange both tetrahedra.
-/

public section

open CategoryTheory SimplicialCategory MonoidalCategory Opposite SSet Limits
open CartesianMonoidalCategory (fst snd braiding_hom_fst braiding_hom_snd)
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage

open HomotopyTwoCategory Quasicategories JointTetrahedron JointTetrahedron.Relative HornFamilies

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
local notation "V" => SimplicialCategory.homEquiv'
variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))

local notation "F" => opOneCell g
local notation "G" => opOneCell f

variable [Quasicategory (sHom X Y)]

theorem omegaFamily_opposite : (leftOpposite f g η ε).hom ≫ omegaFamily F G η ε = tauFamily f g η ε := by
  let := kanComplex_rightSpace F G η ε
  have a := omega_spec F G η ε
  have d := tau_spec f g η ε
  erw [leftOpposite, Iso.refl_hom, Category.id_comp]
  apply horn_ext
  · exact a.square.trans d.square.symm
  · exact a.unitSide.trans d.unitSide.symm
  · exact a.lower.trans d.lower.symm

variable [Quasicategory (sHom Y X)]

omit [Quasicategory (sHom X Y)] in
theorem tauFamily_opposite : (rightOpposite f g η ε).hom ≫ tauFamily F G η ε = omegaFamily f g η ε := by
  let := kanComplex_leftSpace F G η ε
  have a := tau_spec F G η ε
  have d := omega_spec f g η ε
  erw [rightOpposite, Iso.refl_hom, Category.id_comp]
  apply horn_ext
  · exact a.square.trans d.square.symm
  · exact a.unitSide.trans d.unitSide.symm
  · exact a.lower.trans d.lower.symm

local notation "O" => omegaInput f g η ε
local notation "T" => tauInput f g η ε
local notation "O'" => omegaInput F G η ε
local notation "T'" => tauInput F G η ε
local notation "L" => leftSpace f g η ε
local notation "R" => rightSpace f g η ε

/-- The two factors switch positions while each triangle retains its simplex. -/
abbrev swapFactors : L ⊗ R ≅ leftSpace F G η ε ⊗ rightSpace F G η ε :=
  (β_ L R) ≪≫ ((rightOpposite f g η ε) ⊗ᵢ (leftOpposite f g η ε))

local notation "σ" => swapFactors f g η ε
local notation "S" => spaceOverTriangles f g η ε
local notation "S'" => spaceOverTriangles F G η ε

private theorem horns :
    (T).hornMap = (σ).hom ≫ (O').hornMap ∧ (O).hornMap = (σ).hom ≫ (T').hornMap := by
  change fst L R ≫ tauFamily f g η ε = (σ).hom ≫ snd _ _ ≫ omegaFamily F G η ε ∧
    snd L R ≫ omegaFamily f g η ε = (σ).hom ≫ fst _ _ ≫ tauFamily F G η ε
  simp only [swapFactors, Iso.trans_hom, tensorIso_hom, Category.assoc,
    CartesianMonoidalCategory.tensorHom_snd_assoc, CartesianMonoidalCategory.tensorHom_fst_assoc,
    CartesianMonoidalCategory.braiding_hom_snd_assoc, CartesianMonoidalCategory.braiding_hom_fst_assoc,
    omegaFamily_opposite, tauFamily_opposite, and_self]

private theorem exchange_base {A B Q : SSet.{v}} {b : A ⟶ extensionCore ∂Δ[2] Q}
    {c : B ⟶ extensionCore ∂Δ[2] Q} (s t : Horn b) (s' t' : Horn c) (k : A ≅ B)
    (h₁ : t.hornMap = k.hom ≫ s'.hornMap) (h₂ : s.hornMap = k.hom ≫ t'.hornMap) :
    ∃ e : solutions s t ≅ solutions s' t',
      e.hom ≫ base s' t' = base s t ≫ k.hom ∧
      e.hom ≫ left s' t' ≫ wholeMap s' = right s t ≫ wholeMap t ∧
      e.hom ≫ right s' t' ≫ wholeMap t' = left s t ≫ wholeMap s := by
  obtain ⟨a, ha, al, ar⟩ := base_change s' t' t s k.hom h₁ h₂
  let := ha.isIso_fst_of_isIso
  let i := pullbackSymmetry (faceMap s) (faceMap t)
  have h : i.hom ≫ right t s = left s t := pullbackSymmetry_hom_comp_snd ..
  have l : i.hom ≫ left t s = right s t := pullbackSymmetry_hom_comp_fst ..
  refine ⟨i ≪≫ asIso a, ?_, ?_, ?_⟩
  have bo : base t s = right t s ≫ parameter s := rfl
  · change (i.hom ≫ a) ≫ base s' t' = _
    rw [Category.assoc, ha.w, ← Category.assoc, bo, ← Category.assoc, h, same_base]
  · change (i.hom ≫ a) ≫ left s' t' ≫ wholeMap s' = _
    rw [Category.assoc, al, ← Category.assoc, l]
  · change (i.hom ≫ a) ≫ right s' t' ≫ wholeMap t' = _
    rw [Category.assoc, ar, ← Category.assoc, h]

private theorem exchange_exists :
    ∃ e : S ≅ S', e.hom ≫ projection F G η ε = projection f g η ε ≫ (σ).hom ∧
      e.hom ≫ firstDiagram F G η ε = secondDiagram f g η ε ∧
      e.hom ≫ secondDiagram F G η ε = firstDiagram f g η ε :=
  exchange_base O T O' T' σ (horns f g η ε).1 (horns f g η ε).2

/-- Reverse the adjoints, keeping the two edges and all parameters. -/
def oppositeIso : S ≅ S' := (exchange_exists f g η ε).choose

local notation "e" => oppositeIso f g η ε

@[reassoc] theorem opposite_projection :
    (e).hom ≫ projection F G η ε = projection f g η ε ≫ (σ).hom :=
  (exchange_exists f g η ε).choose_spec.1

@[reassoc] theorem opposite_first :
    (e).hom ≫ firstDiagram F G η ε = secondDiagram f g η ε :=
  (exchange_exists f g η ε).choose_spec.2.1

@[reassoc] theorem opposite_second :
    (e).hom ≫ secondDiagram F G η ε = firstDiagram f g η ε :=
  (exchange_exists f g η ε).choose_spec.2.2

@[reassoc] theorem inverse_first :
    (e).inv ≫ firstDiagram f g η ε = secondDiagram F G η ε :=
  (Iso.inv_comp_eq _).mpr (opposite_second f g η ε).symm

@[reassoc] theorem inverse_second :
    (e).inv ≫ secondDiagram f g η ε = firstDiagram F G η ε :=
  (Iso.inv_comp_eq _).mpr (opposite_first f g η ε).symm

@[reassoc] theorem inverse_projection :
    (e).inv ≫ projection f g η ε = projection F G η ε ≫ (σ).inv := by
  apply (Iso.inv_comp_eq _).mpr
  rw [← Category.assoc, opposite_projection, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The 013 triangle of the whole family is unchanged, even though its
two presenting tetrahedra are exchanged. -/
theorem opposite_common {K : SSet.{v}} (a : K ⟶ S) :
    (a ≫ (e).hom) ≫ firstDiagram F G η ε ≫
        extensionCoreRestriction (stdSimplex.δ (2 : Fin 4)) (sHom Y Y) =
      a ≫ firstDiagram f g η ε ≫
        extensionCoreRestriction (stdSimplex.δ (2 : Fin 4)) (sHom Y Y) := by
  have h := (solution_iff O T (projection f g η ε) (firstDiagram f g η ε)
    (secondDiagram f g η ε)).mp ⟨𝟙 S, Category.id_comp _, Category.id_comp _, Category.id_comp _⟩
  rw [Category.assoc a, ← Category.assoc (oppositeIso f g η ε).hom, opposite_first]
  exact congrArg (a ≫ ·) h.2.2.symm

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage
