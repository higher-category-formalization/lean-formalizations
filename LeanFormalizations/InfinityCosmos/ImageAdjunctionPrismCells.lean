module

public import LeanFormalizations.InfinityCosmos.MiddleDeltaCell
import LeanFormalizations.InfinityCosmos.CosmologicalRepresentability
import all LeanFormalizations.InfinityCosmos.MiddleDeltaCell
import all LeanFormalizations.InfinityCosmos.NormalizedAdjunctionPrism
import all LeanFormalizations.InfinityCosmos.FirstDeltaCell
import all LeanFormalizations.InfinityCosmos.AdjunctionGammaPrism
import all LeanFormalizations.Quasicategories.InverseKanHomotopyInvariance

/-!
# The enriched image of the varying prism cells

Track the actual representatives of Elements 2.1.1 under an enriched
functor as in 2.1.3. In the external calculation of
[A2 §3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#3-comparing-the-next-path)
we keep the free square of γ, the first two δ cells and the common
triangle variable. The comparison with the last cell is separate.
-/

public section

open CategoryTheory SimplicialCategory SSet Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u w

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.ImagePrismCells

open HomotopyTwoCategory Quasicategories TrianglePrism

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε)
  {D : Type w} [Category.{v} D] [SimplicialCategory D] (F : EnrichedFunctor SSet.{v} C D)
  {K : SSet.{v}}

local notation "Ff" => imageArrow F f
local notation "Fg" => imageArrow F g
local notation "η'" => imageUnit f g η F
local notation "ε'" => imageCounit f g ε F
local notation "α'" => imageRight f g η ε α F
local notation "A" => SSet.yonedaEquiv.symm α.simplex
local notation "A'" => SSet.yonedaEquiv.symm (Edge.CompStruct.simplex α')
local notation "G" => Gamma.space A
local notation "G'" => Gamma.space A'
local notation "W" => eHomWhiskerLeft SSet Y (f : X ⟶ Y)
local notation "W'" => eHomWhiskerLeft SSet (F.obj Y) (Ff : F.obj X ⟶ F.obj Y)

private theorem whisker : W ≫ F.map Y Y = F.map Y X ≫ W' :=
  eCoyoneda_map_naturality F Y (show X ⟶ Y from f)

theorem chosen : Gamma.chosen A ≫ F.map Y X = Gamma.chosen A' := by
  rw [Gamma.chosen, Gamma.chosen, Category.assoc, SSet.yonedaEquiv_symm_comp,
    imageRight_simplex]

private theorem gamma_frame (x : K ⟶ G) :
    Gamma.frame.ι ▷ K ≫ Gamma.family A x ≫ F.map Y X =
      fst _ K ≫ Gamma.frame.ι ≫ Gamma.chosen A' := by
  rw [← Category.assoc, Gamma.family_frame, Category.assoc, Category.assoc, chosen]

variable [Quasicategory (sHom (F.obj Y) (F.obj X))]

def gammaMap : G ⟶ G' :=
  (Gamma.familyEquiv A' G).symm
    ⟨Gamma.family A (𝟙 G) ≫ F.map Y X, gamma_frame f g η ε α F _⟩

local notation "M" => gammaMap f g η ε α F

theorem gamma_family (x : K ⟶ G) :
    Gamma.family A' (x ≫ M) = Gamma.family A x ≫ F.map Y X := by
  have h : Gamma.family A' M = Gamma.family A (𝟙 G) ≫ F.map Y X := by
    rw [← Gamma.familyEquiv_val, gammaMap, Equiv.apply_symm_apply]
  rw [Gamma.family, Category.assoc x, uncurry_natural_left, ← Gamma.family, h,
    Gamma.family, Gamma.family, Category.id_comp, ← Category.assoc, ← uncurry_natural_left]

theorem whiskered (x : K ⟶ G) :
    Gamma.family A' (x ≫ M) ≫ W' = Gamma.family A x ≫ W ≫ F.map Y Y := by
  rw [gamma_family, Category.assoc, whisker]

local notation "B" => FirstDeltaCell.space f g η ε α
local notation "B'" => FirstDeltaCell.space Ff Fg η' ε' α'
local notation "q" => FirstDeltaCell.projection f g η ε α
local notation "q'" => FirstDeltaCell.projection Ff Fg η' ε' α'
local notation "b" => FirstDeltaCell.family f g η ε α
local notation "b'" => FirstDeltaCell.family Ff Fg η' ε' α'

private theorem first_boundary (z : K ⟶ B) :
    FirstDeltaCell.Boundary Ff Fg η' ε' α' ((z ≫ q) ≫ M) (b z ≫ F.map Y Y) := by
  obtain ⟨a, c, d⟩ := FirstDeltaCell.family_boundary f g η ε α z
  rw [FirstDeltaCell.Boundary, ← Category.assoc (stdSimplex.δ 0 ▷ K), a,
    ← Category.assoc (stdSimplex.δ 2 ▷ K), c, ← Category.assoc (stdSimplex.δ 3 ▷ K), d,
    FirstDeltaCell.face, FirstDeltaCell.face, whiskered]
  simp only [Category.assoc, SSet.yonedaEquiv_symm_comp, σ_naturality_apply, imageCounit_edge,
    and_self]

def firstMap : B ⟶ B' :=
  (FirstDeltaCell.familyEquiv Ff Fg η' ε' α' B).symm
    ⟨(((𝟙 B) ≫ q) ≫ M, b (𝟙 B) ≫ F.map Y Y), first_boundary f g η ε α F _⟩

local notation "N" => firstMap f g η ε α F

theorem first_spec :
    N ≫ q' = q ≫ M ∧ b' N = b (𝟙 B) ≫ F.map Y Y := by
  have h := FirstDeltaCell.familyEquiv_val Ff Fg η' ε' α' N
  rw [firstMap, Equiv.apply_symm_apply] at h
  refine ⟨(Prod.mk.inj h.symm).1.trans ?_, (Prod.mk.inj h.symm).2⟩
  rw [Category.id_comp]

theorem first_family (z : K ⟶ B) :
    b' (z ≫ N) = b z ≫ F.map Y Y := by
  rw [FirstDeltaCell.family_natural, (first_spec f g η ε α F).2,
    ← Category.assoc, ← FirstDeltaCell.family_natural, Category.comp_id]

local notation "Z" => MiddleDeltaCell.space f g η ε α
local notation "Z'" => MiddleDeltaCell.space Ff Fg η' ε' α'
local notation "p" => MiddleDeltaCell.projection f g η ε α
local notation "p'" => MiddleDeltaCell.projection Ff Fg η' ε' α'
local notation "d" => MiddleDeltaCell.family f g η ε α
local notation "d'" => MiddleDeltaCell.family Ff Fg η' ε' α'

private theorem middle_boundary (z : K ⟶ Z) :
    MiddleDeltaCell.Boundary Ff Fg η' ε' α' ((z ≫ p) ≫ N) (d z ≫ F.map Y Y) := by
  obtain ⟨a, c, h⟩ := MiddleDeltaCell.family_boundary f g η ε α z
  rw [MiddleDeltaCell.Boundary, ← Category.assoc (stdSimplex.δ 0 ▷ K), a,
    ← Category.assoc (stdSimplex.δ 1 ▷ K), c, ← Category.assoc (stdSimplex.δ 3 ▷ K), h,
    MiddleDeltaCell.overlap, MiddleDeltaCell.overlap, first_family,
    MiddleDeltaCell.lower, MiddleDeltaCell.lower, Category.assoc (z ≫ p) N,
    (first_spec f g η ε α F).1, ← Category.assoc (z ≫ p) q, whiskered]
  simp only [Category.assoc, omega_image, and_self]

def middleMap : Z ⟶ Z' :=
  (MiddleDeltaCell.familyEquiv Ff Fg η' ε' α' Z).symm
    ⟨(((𝟙 Z) ≫ p) ≫ N, d (𝟙 Z) ≫ F.map Y Y), middle_boundary f g η ε α F _⟩

local notation "L" => middleMap f g η ε α F

theorem middle_spec :
    L ≫ p' = p ≫ N ∧ d' L = d (𝟙 Z) ≫ F.map Y Y := by
  have h := MiddleDeltaCell.familyEquiv_val Ff Fg η' ε' α' L
  rw [middleMap, Equiv.apply_symm_apply] at h
  refine ⟨(Prod.mk.inj h.symm).1.trans ?_, (Prod.mk.inj h.symm).2⟩
  rw [Category.id_comp]

theorem middle_family (z : K ⟶ Z) :
    d' (z ≫ L) = d z ≫ F.map Y Y := by
  rw [MiddleDeltaCell.family_natural, (middle_spec f g η ε α F).2,
    ← Category.assoc, ← MiddleDeltaCell.family_natural, Category.comp_id]

theorem common_triangle (z : K ⟶ Z) :
    stdSimplex.δ 2 ▷ K ≫ d' (z ≫ L) =
      (stdSimplex.δ 2 ▷ K ≫ d z) ≫ F.map Y Y := by
  rw [middle_family, Category.assoc]

variable [Quasicategory (sHom Y X)]

theorem gamma_center (K : SSet.{v}) :
    Gamma.center A K ≫ M = Gamma.center A' K := by
  apply (Gamma.familyEquiv A' K).injective
  apply Subtype.ext
  rw [Gamma.familyEquiv_val, Gamma.familyEquiv_val, gamma_family, Gamma.center_family,
    Gamma.center_family, Category.assoc, chosen]

theorem first_center (K : SSet.{v}) :
    FirstDeltaCell.center f g η ε α K ≫ N = FirstDeltaCell.center Ff Fg η' ε' α' K := by
  obtain ⟨a, c⟩ := FirstDeltaCell.center_spec f g η ε α K
  obtain ⟨a', c'⟩ := FirstDeltaCell.center_spec Ff Fg η' ε' α' K
  apply (FirstDeltaCell.familyEquiv Ff Fg η' ε' α' K).injective
  apply Subtype.ext
  rw [FirstDeltaCell.familyEquiv_val, FirstDeltaCell.familyEquiv_val, first_family,
    a', c', c, Category.assoc _ N, (first_spec f g η ε α F).1, ← Category.assoc _ q,
    a, gamma_center]
  simp only [Normalized.firstCell, Category.assoc, SSet.yonedaEquiv_symm_comp,
    σ_naturality_apply, imageCounit_edge]

private theorem compare {S T : SSet.{v}} [S.KanComplex] [T.KanComplex]
    (j : S ⟶ T) {u : S ⟶ Δ[0]} {v : T ⟶ Δ[0]}
    (hu : HasSimplicialHomotopyInverse u) (hv : HasSimplicialHomotopyInverse v) :
    HasSimplicialHomotopyInverse j := by
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  apply InverseLimitMatching.homotopyInverse_of_comp_right j v hv
  rwa [stdSimplex.isTerminalObj₀.hom_ext (j ≫ v) u]

theorem gamma_equivalence : HasSimplicialHomotopyInverse M := by
  let := Gamma.kan_space A
  let := Gamma.kan_space A'
  exact compare M (Gamma.contractible A) (Gamma.contractible A')

variable [Quasicategory (sHom Y Y)] [Quasicategory (sHom (F.obj Y) (F.obj Y))]

theorem first_equivalence : HasSimplicialHomotopyInverse N := by
  let := FirstDeltaCell.kan_space f g η ε α
  let := FirstDeltaCell.kan_space Ff Fg η' ε' α'
  exact compare N (FirstDeltaCell.contractible f g η ε α)
    (FirstDeltaCell.contractible Ff Fg η' ε' α')

theorem middle_equivalence : HasSimplicialHomotopyInverse L := by
  let := MiddleDeltaCell.kan_space f g η ε α
  let := MiddleDeltaCell.kan_space Ff Fg η' ε' α'
  exact compare L (MiddleDeltaCell.contractible f g η ε α)
    (MiddleDeltaCell.contractible Ff Fg η' ε' α')

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.ImagePrismCells
