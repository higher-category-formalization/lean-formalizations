module

public import LeanFormalizations.InfinityCosmos.AdjunctionPrismNormalization
public import LeanFormalizations.InfinityCosmos.ImageAdjunctionPrismCells
import all LeanFormalizations.InfinityCosmos.JointTetrahedronFamilies
import all LeanFormalizations.Quasicategories.InverseKanHomotopyInvariance

/-!
# Enriched images of both varying adjunction prisms

For [A2 §3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#3-comparing-the-next-path)
we keep the two triangles fixed and allow all prism cells to vary. The
shared 013 triangle is transported strictly. Normalization then reduces
the comparison of homotopy types to that of the two joint tetrahedra.
-/

public section

open CategoryTheory SimplicialCategory SSet Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u w

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.AdjunctionPrisms

open HomotopyTwoCategory Quasicategories TrianglePrism

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
  {D : Type w} [Category.{v} D] [SimplicialCategory D] (F : EnrichedFunctor SSet.{v} C D)
  {K : SSet.{v}}

local notation "Ff" => imageArrow F f
local notation "Fg" => imageArrow F g
local notation "η'" => imageUnit f g η F
local notation "ε'" => imageCounit f g ε F
local notation "α'" => imageRight f g η ε α F

open ImagePrismCells JointTetrahedron
variable [Quasicategory (sHom Y Y)] [Quasicategory (sHom (F.obj Y) (F.obj X))]
    [Quasicategory (sHom (F.obj Y) (F.obj Y))]
local notation "T" => tau f g η ε β
local notation "T'" => tau Ff Fg η' ε' (imageLeft f g η ε β F)
local notation "zmap" => middleMap f g η ε α F

private theorem matchTau (z : K ⟶ MiddleDeltaCell.space f g η ε α) (a : K ⟶ extensions T)
    (h : z ≫ MiddleDeltaCell.missing f g η ε α = a ≫ missing T) :
    ∃ a' : K ⟶ extensions T', JointTetrahedron.family T' a' = JointTetrahedron.family T a ≫ F.map Y Y ∧
      (z ≫ zmap) ≫ MiddleDeltaCell.missing Ff Fg η' ε' α' = a' ≫ missing T' := by
  obtain ⟨a', e⟩ := JointTetrahedron.exists_family T' (JointTetrahedron.family T a ≫ F.map Y Y)
    (by rw [← Category.assoc, family_horn, Category.assoc, tau_image])
  refine ⟨a', e, (MiddleDeltaCell.same_face Ff Fg η' ε' α' T' _ _).mp ?_⟩
  rw [common_triangle, (MiddleDeltaCell.same_face f g η ε α T z a).mpr h, e, Category.assoc]

local notation "β'" => imageLeft f g η ε β F
local notation "U" => space f g η ε α β
local notation "U'" => space Ff Fg η' ε' α' β'
local notation "m" => middleCell f g η ε α β
local notation "t" => lastCell f g η ε α β
local notation "m'" => middleCell Ff Fg η' ε' α' β'
local notation "t'" => lastCell Ff Fg η' ε' α' β'

private theorem transport :
    ∃ k : U ⟶ U', k ≫ m' = m ≫ zmap ∧
      JointTetrahedron.family T' (k ≫ t') = JointTetrahedron.family T t ≫ F.map Y Y := by
  obtain ⟨a, ha, h⟩ := matchTau f g η ε α β F m t pullback.condition.symm
  refine ⟨pullback.lift a (m ≫ zmap) h.symm, pullback.lift_snd .., ?_⟩
  rw [lastCell, pullback.lift_fst, ha]

/-- Change models on the full γ and δ prisms, including the final τ cell. -/
def image : U ⟶ U' := (transport f g η ε α β F).choose

local notation "L" => image f g η ε α β F

theorem image_middle : L ≫ m' = m ≫ zmap :=
  (transport f g η ε α β F).choose_spec.1

theorem image_gamma (z : K ⟶ U) :
    gamma Ff Fg η' ε' α' β' (z ≫ L) = gamma f g η ε α β z ≫ gammaMap f g η ε α F := by
  rw [gamma, gamma, Category.assoc z, image_middle]
  simp only [Category.assoc, ← Category.assoc zmap, (middle_spec f g η ε α F).1,
    (first_spec f g η ε α F).1]

theorem image_last (z : K ⟶ U) :
    JointTetrahedron.family T' ((z ≫ L) ≫ t') =
      JointTetrahedron.family T (z ≫ t) ≫ F.map Y Y := by
  have h := (transport f g η ε α β F).choose_spec.2
  change JointTetrahedron.family T' (L ≫ t') = _ at h
  rw [Category.assoc z, JointTetrahedron.family, Category.assoc z,
    uncurry_natural_left, ← JointTetrahedron.family, h]
  simp only [JointTetrahedron.family, Category.assoc, uncurry_natural_left]

local notation "A" => SSet.yonedaEquiv.symm α.simplex
local notation "A'" => SSet.yonedaEquiv.symm (Edge.CompStruct.simplex α')

/-- Both actual prisms are postcomposed, for arbitrary simplicial parameters. -/
theorem image_diagrams (z : K ⟶ U) :
    Gamma.family A' (gamma Ff Fg η' ε' α' β' (z ≫ L)) =
      Gamma.family A (gamma f g η ε α β z) ≫ F.map Y X ∧
    family Ff Fg η' ε' α' β' (z ≫ L) = family f g η ε α β z ≫ F.map Y Y := by
  constructor
  · rw [image_gamma, gamma_family]
  obtain ⟨a, b, c⟩ := cells f g η ε α β z
  obtain ⟨a', b', c'⟩ := cells Ff Fg η' ε' α' β' (z ≫ L)
  apply TrianglePrism.family_ext
  intro j
  rw [← Category.assoc]
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
  · rw [a', a, Category.assoc z, image_middle, ← Category.assoc z,
      Category.assoc (z ≫ m), (middle_spec f g η ε α F).1,
      ← Category.assoc (z ≫ m), first_family]
  · rw [b', b, Category.assoc z, image_middle, ← Category.assoc z, middle_family]
  · rw [c', c, image_last]

variable [Quasicategory (sHom Y X)]
local notation "I" => inclusion f g η ε α β
local notation "I'" => inclusion Ff Fg η' ε' α' β'
local notation "H" => imageTetrahedraMap f g η ε α β F

/-- Including normalized data commutes strictly with change of model. -/
theorem inclusion_image : I ≫ L = H ≫ I' := by
  obtain ⟨a, b⟩ := inclusion_diagrams f g η ε α β (𝟙 _)
  rw [Category.id_comp] at a b
  obtain ⟨c, d⟩ := inclusion_diagrams Ff Fg η' ε' α' β' H
  obtain ⟨e, h⟩ := image_diagrams f g η ε α β F I
  apply family_extensionality
  · apply (Gamma.familyEquiv A' _).injective
    apply Subtype.ext
    rw [Gamma.familyEquiv_val, Gamma.familyEquiv_val, e, a, c, Category.assoc, chosen]
  · rw [h, b, d, ← Normalized.assemble_image f g η ε α β F (𝟙 _), Category.id_comp]

/-- Local categorical equivalence at Y alone suffices for the pair of prisms. -/
theorem image_equivalence (h : categoricalEquivalences (F.map Y Y)) :
    HasSimplicialHomotopyInverse L := by
  let := kan_joint (omega f g η ε α) T
  let := kan_joint (omega Ff Fg η' ε' α') T'
  let := kan_space f g η ε α β
  let := kan_space Ff Fg η' ε' α' β'
  let : IsIso (toKanHomotopyCategory.map I) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 (inclusion_equivalence f g η ε α β)
  let : IsIso (toKanHomotopyCategory.map H) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hasSimplicialHomotopyInverse_imageTetrahedraMap f g η ε α β F h)
  let : IsIso (toKanHomotopyCategory.map I') :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (inclusion_equivalence Ff Fg η' ε' α' β')
  let : IsIso (toKanHomotopyCategory.map I ≫ toKanHomotopyCategory.map L) := by
    rw [← Functor.map_comp, inclusion_image, Functor.map_comp]
    infer_instance
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (IsIso.of_isIso_comp_left (toKanHomotopyCategory.map I) _)

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.AdjunctionPrisms
