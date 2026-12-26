module

public import LeanFormalizations.InfinityCosmos.AdjunctionTriangleSpaces
import all LeanFormalizations.InfinityCosmos.AdjunctionTriangleSpaces
public import LeanFormalizations.InfinityCosmos.PrescribedTrianglePaths
import all LeanFormalizations.InfinityCosmos.PrescribedTrianglePaths
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposePaths
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposeHomotopy
import LeanFormalizations.InfinityCosmos.CosmologicalRepresentability
import LeanFormalizations.Quasicategories.SectionSpaceRestriction

/-!
# Triangle boundaries over families of units and counits

For fixed f and g vary the actual unit and counit in their cylinder
mapping fibers. The two boundaries for *Elements*, Definition 2.1.1,
use the corresponding whiskerings and the constant identity edge.
-/

public section

open CategoryTheory Limits SimplicialCategory SSet MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial

universe v u w

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Varying

open HomotopyTwoCategory Quasicategories PrescribedTriangle Transpose

noncomputable section

section Boundary

variable {T Q : SSet.{v}} {x y : Q _⦋0⦌}

private theorem exists_rim [T.KanComplex] (a b : Δ[1] ⊗ T ⟶ Q)
    (ha : leftCylinderEndpoint 0 T ≫ a = SSet.const x)
    (ha' : leftCylinderEndpoint 1 T ≫ a = SSet.const y)
    (hb : leftCylinderEndpoint 0 T ≫ b = SSet.const y)
    (hb' : leftCylinderEndpoint 1 T ≫ b = SSet.const x) :
    ∃ d : T ⟶ extensionCore ∂Δ[2] Q,
      boundary.ι 2 ▷ T ≫ uncurry (d ≫ underlying _ _) = a ∧
      boundary.ι 0 ▷ T ≫ uncurry (d ≫ underlying _ _) = b ∧
      boundary.ι 1 ▷ T ≫ uncurry (d ≫ underlying _ _) = fixed T (Edge.id x) := by
  let l := familyEdge ha ha'
  let r := familyEdge hb hb'
  let i := familyEdge (fixed_start T (Edge.id x)) (fixed_end T (Edge.id x))
  obtain ⟨e, h⟩ := transpose_surjective (rim l r i)
  obtain ⟨d, hd⟩ := (equivalenceCoreLiftEquiv _ _).surjective (curry e)
  change d ≫ underlying _ _ = curry e at hd
  refine ⟨d, ?_, ?_, ?_⟩ <;> rw [hd, uncurry_curry] <;> apply transpose_injective <;>
    rw [← transpose_pre, h]
  · rw [rim₂]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv _
  · rw [rim₀]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv _
  · rw [rim₁]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv _

/-- Read the three cylinders in a specified boundary. -/
structure Sides (d : T ⟶ extensionCore ∂Δ[2] Q) (a b c : Δ[1] ⊗ T ⟶ Q) : Prop where
  first : boundary.ι 2 ▷ T ≫ uncurry (d ≫ underlying _ _) = a
  second : boundary.ι 0 ▷ T ≫ uncurry (d ≫ underlying _ _) = b
  diagonal : boundary.ι 1 ▷ T ≫ uncurry (d ≫ underlying _ _) = c

variable {d : T ⟶ extensionCore ∂Δ[2] Q} {a b c : Δ[1] ⊗ T ⟶ Q}

theorem Sides.pre (h : Sides d a b c) {S : SSet.{v}} (k : S ⟶ T) :
    Sides (k ≫ d) (Δ[1] ◁ k ≫ a) (Δ[1] ◁ k ≫ b) (Δ[1] ◁ k ≫ c) := by
  constructor <;> rw [Category.assoc, uncurry_natural_left, ← whisker_exchange_assoc]
  · rw [h.first]
  · rw [h.second]
  · rw [h.diagonal]

theorem Sides.post (h : Sides d a b c) {R : SSet.{v}} (m : Q ⟶ R) :
    Sides (d ≫ extensionCorePostcomp _ m) (a ≫ m) (b ≫ m) (c ≫ m) := by
  constructor <;> rw [Category.assoc, underlying, extensionCorePostcomp, equivalenceCoreMap_ι,
    ← Category.assoc, uncurry_natural_right, ← Category.assoc]
  · exact congrArg (· ≫ m) h.first
  · exact congrArg (· ≫ m) h.second
  · exact congrArg (· ≫ m) h.diagonal

theorem Sides.unique (h : Sides d a b c) {d' : T ⟶ extensionCore ∂Δ[2] Q}
    (h' : Sides d' a b c) : d = d' := by
  rw [← cancel_mono (underlying _ _)]
  exact uncurry_injective (boundary_ext (h.first.trans h'.first.symm)
    (h.second.trans h'.second.symm) (h.diagonal.trans h'.diagonal.symm))

theorem point_sides (e : Q.Edge x y) (f : Q.Edge y x) :
    Sides (point _ _ (rim e f (Edge.id x))) (fixed Δ[0] e) (fixed Δ[0] f)
      (fixed Δ[0] (Edge.id x)) := by
  have h := uncurry_functionSpaceDiagramPoint (rim e f (Edge.id x)) Δ[0]
  rw [stdSimplex.isTerminalObj₀.hom_ext
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[0]) (𝟙 _), Category.id_comp] at h
  constructor <;> rw [underlying, point_ι, h, CartesianMonoidalCategory.whiskerRight_fst_assoc]
  · rw [rim₂]
  · rw [rim₀]
  · rw [rim₁]

end Boundary

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y Z : C}
local notation "V" => SimplicialCategory.homEquiv'

private theorem pre_vertex (a : of X ⟶ of Y) (b : of Y ⟶ of Z) :
    (eHomWhiskerRight SSet (show X ⟶ Y from a) Z).app _ (V Y Z b) = V X Z (a ≫ b) :=
  congrArg (HomotopyCategory.objEquiv (X := sHom X Z))
    (CatEnrichedOrdinary.homEquiv_comp a b).symm

variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  {T : SSet.{v}} [T.KanComplex] (p : T ⟶ unitMappingFiber f g) (q : T ⟶ counitMappingFiber f g)

local notation "LU" => eHomWhiskerLeft (C := C) SSet X (f : X ⟶ Y)
local notation "LC" => eHomWhiskerRight (C := C) SSet (f : X ⟶ Y) Y
local notation "RU" => eHomWhiskerRight (C := C) SSet (g : Y ⟶ X) X
local notation "RC" => eHomWhiskerLeft (C := C) SSet Y (g : Y ⟶ X)

private theorem left_data :
    ∃ d, Sides d (run p ≫ LU) (run q ≫ LC) (fixed T (Edge.id (V X Y f))) := by
  have h := (cylinderMappingFiberHomEquiv _ _ p).property
  have k := (cylinderMappingFiberHomEquiv _ _ q).property
  obtain ⟨d, a, b, c⟩ := exists_rim (x := V X Y f) (y := V X Y (f ≫ g ≫ f))
    (run p ≫ LU) (run q ≫ LC)
    (by erw [← Category.assoc, run, h.1, SSet.const_comp, post_vertex (𝟙 (of X)) f, Category.id_comp f])
    (by erw [← Category.assoc, run, h.2, SSet.const_comp,
      post_vertex (f ≫ g) f, Category.assoc f g f]; rfl)
    (by erw [← Category.assoc, run, k.1, SSet.const_comp, pre_vertex f (g ≫ f)]; rfl)
    (by erw [← Category.assoc, run, k.2, SSet.const_comp, pre_vertex f (𝟙 (of Y)), Category.comp_id f])
  exact ⟨d, a, b, c⟩

private theorem right_data :
    ∃ d, Sides d (run p ≫ RU) (run q ≫ RC) (fixed T (Edge.id (V Y X g))) := by
  have h := (cylinderMappingFiberHomEquiv _ _ p).property
  have k := (cylinderMappingFiberHomEquiv _ _ q).property
  obtain ⟨d, a, b, c⟩ := exists_rim (x := V Y X g) (y := V Y X ((g ≫ f) ≫ g))
    (run p ≫ RU) (run q ≫ RC)
    (by erw [← Category.assoc, run, h.1, SSet.const_comp, pre_vertex g (𝟙 (of X)), Category.comp_id g])
    (by erw [← Category.assoc, run, h.2, SSet.const_comp, pre_vertex g (f ≫ g), Category.assoc g f g]; rfl)
    (by erw [← Category.assoc, run, k.1, SSet.const_comp, post_vertex (g ≫ f) g]; rfl)
    (by erw [← Category.assoc, run, k.2, SSet.const_comp, post_vertex (𝟙 (of Y)) g, Category.id_comp g])
  exact ⟨d, a, b, c⟩

def leftRim : T ⟶ extensionCore ∂Δ[2] (sHom X Y) := (left_data f g p q).choose
def rightRim : T ⟶ extensionCore ∂Δ[2] (sHom Y X) := (right_data f g p q).choose

theorem left_sides :
    Sides (leftRim f g p q) (run p ≫ LU) (run q ≫ LC) (fixed T (Edge.id (V X Y f))) :=
  (left_data f g p q).choose_spec

theorem right_sides :
    Sides (rightRim f g p q) (run p ≫ RU) (run q ≫ RC) (fixed T (Edge.id (V Y X g))) :=
  (right_data f g p q).choose_spec

section Points

variable (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  (z : Δ[0] ⟶ T) (hu : z ≫ p = Transpose.vertex η) (hc : z ≫ q = Transpose.vertex ε)

include hu hc

theorem left_point :
    z ≫ leftRim f g p q =
      point _ _ (rim (leftFirst f g η) (leftSecond f g ε) (Edge.id (V X Y f))) := by
  have h := (left_sides f g p q).pre z
  rw [← Category.assoc, ← Category.assoc, ← run_naturality, ← run_naturality,
    hu, hc, run_vertex, run_vertex, fixed, fixed, fixed,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc,
    Category.assoc, Category.assoc, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at h
  erw [post_edge η f, pre_edge f ε] at h
  exact h.unique (point_sides _ _)

theorem right_point :
    z ≫ rightRim f g p q =
      point _ _ (rim (rightFirst f g η) (rightSecond f g ε) (Edge.id (V Y X g))) := by
  have h := (right_sides f g p q).pre z
  rw [← Category.assoc, ← Category.assoc, ← run_naturality, ← run_naturality,
    hu, hc, run_vertex, run_vertex, fixed, fixed, fixed,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc,
    Category.assoc, Category.assoc, SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp] at h
  erw [pre_edge g η, post_edge ε g] at h
  exact h.unique (point_sides _ _)

end Points

section Transport

variable {D : Type w} [Category.{v} D] [SimplicialCategory D]
    (F : EnrichedFunctor SSet.{v} C D)
local notation "Ff" => imageArrow F f
local notation "Fg" => imageArrow F g

private theorem post_nat (A : C) :
    eHomWhiskerLeft SSet A (show X ⟶ Y from f) ≫ F.map A Y =
      F.map A X ≫ eHomWhiskerLeft SSet (F.obj A) (show F.obj X ⟶ F.obj Y from Ff) :=
  eCoyoneda_map_naturality F A (show X ⟶ Y from f)

private theorem pre_nat (A : C) :
    eHomWhiskerRight SSet (show X ⟶ Y from f) A ≫ F.map X A =
      F.map Y A ≫ eHomWhiskerRight SSet (show F.obj X ⟶ F.obj Y from Ff) (F.obj A) := by
  have hv : eHomEquiv SSet.{v} (show F.obj X ⟶ F.obj Y from Ff) =
      eHomEquiv SSet.{v} (show X ⟶ Y from f) ≫ F.map X Y := by
    change eHomEquiv SSet.{v} ((eHomEquiv SSet.{v}).symm _) = _
    exact Equiv.apply_symm_apply _ _
  unfold eHomWhiskerRight
  rw [Category.assoc, Category.assoc, F.map_comp, whiskerRight_comp_tensorHom_assoc,
    leftUnitor_inv_comp_tensorHom_assoc, ← hv]

variable {T' : SSet.{v}} [T'.KanComplex] (p' : T' ⟶ unitMappingFiber (imageArrow F f) (imageArrow F g))
    (q' : T' ⟶ counitMappingFiber (imageArrow F f) (imageArrow F g)) (k : T ⟶ T')
    (hp : k ≫ p' = p ≫ unitMappingFiberMap F f g)
    (hq : k ≫ q' = q ≫ counitMappingFiberMap F f g)

include hp hq

theorem left_natural :
    leftRim f g p q ≫ extensionCorePostcomp _ (F.map X Y) = k ≫ leftRim Ff Fg p' q' := by
  have a := (left_sides f g p q).post (F.map X Y)
  have b := (left_sides Ff Fg p' q').pre k
  rw [← Category.assoc, ← Category.assoc, ← run_naturality, ← run_naturality,
    hp, hq, fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc] at b
  rw [Category.assoc, Category.assoc, fixed, Category.assoc, SSet.yonedaEquiv_symm_comp,
    mapId F f, post_nat f F X, pre_nat f F Y] at a
  unfold run at b
  rw [unitMappingFiberMap_homEquiv, counitMappingFiberMap_homEquiv,
    Category.assoc, Category.assoc] at b
  exact a.unique b

theorem right_natural :
    rightRim f g p q ≫ extensionCorePostcomp _ (F.map Y X) = k ≫ rightRim Ff Fg p' q' := by
  have a := (right_sides f g p q).post (F.map Y X)
  have b := (right_sides Ff Fg p' q').pre k
  rw [← Category.assoc, ← Category.assoc, ← run_naturality, ← run_naturality,
    hp, hq, fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc] at b
  rw [Category.assoc, Category.assoc, fixed, Category.assoc, SSet.yonedaEquiv_symm_comp,
    mapId F g, pre_nat g F X, post_nat g F Y] at a
  unfold run at b
  rw [unitMappingFiberMap_homEquiv, counitMappingFiberMap_homEquiv,
    Category.assoc, Category.assoc] at b
  exact a.unique b

end Transport
end
end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Varying
