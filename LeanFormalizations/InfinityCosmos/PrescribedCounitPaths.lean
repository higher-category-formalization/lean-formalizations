module

public import LeanFormalizations.InfinityCosmos.SelectedCounitPaths
public import LeanFormalizations.InfinityCosmos.FiniteTriangleDiagonal
public import LeanFormalizations.InfinityCosmos.PrescribedAlphaTrace
import all LeanFormalizations.InfinityCosmos.CommonCounitPaths
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.KanReplacement

/-!
# Prescribed triangles as endpoints of a path of counit paths

For adjunction-lifts §§2–3, evaluate a section of the finite stage at β.
Its right triangle gives the endpoint of the trace beginning at α.
Transport the whole trace space into the path space of eligible counits.
The two tetrahedra still have to agree on the middle face.
-/

public section

open CategoryTheory SimplicialCategory SSet MonoidalCategory MorphismProperty HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage

open HomotopyTwoCategory Quasicategories ContractibleLegPaths UnitChoices

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  [Quasicategory (sHom Y Y)] [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)]

section

local notation "V" => SimplicialCategory.homEquiv'
variable (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)

local notation "L" => leftSpace f g η ε
local notation "R" => rightSpace f g η ε
local notation "P" => projection f g η ε
local notation "q" => (P ≫ snd L R)
local notation "a" => rightVertexEquiv f g η ε α
local notation "b" => leftVertexEquiv f g η ε β
local notation "J" => tetrahedra f g η ε α β

private theorem section_trace
    (j : L ⟶ spaceOverTriangles f g η ε) (hj : j ≫ P ≫ fst L R = 𝟙 L) :
    CommonCounit.Span J (cylinderMappingFiber a ((j ≫ q).app _ b)) := by
  let d := FixedBeta.over_left f g η ε β
  have e : (pt b ≫ j) ≫ P ≫ fst L R = 𝟙 _ ≫ pt b := by
    rw [Category.assoc, hj, Category.comp_id, Category.id_comp]
  let k := d.lift (pt b ≫ j) (𝟙 _) e
  let z := SSet.yonedaEquiv k
  let p := FixedBeta.right f g η ε β
  have h : FixedBeta.forget f g η ε β ≫ q = p := by
    rw [FixedBeta.forget, ← Category.assoc, Limits.pullback.condition, Category.assoc,
      CartesianMonoidalCategory.lift_snd, Category.comp_id]
  have hz : p.app _ z = (j ≫ q).app _ b := by
    change p.app _ (SSet.yonedaEquiv k) = _
    rw [← SSet.yonedaEquiv_comp, ← h, ← Category.assoc, show k ≫ _ = _ from d.lift_fst _ _ e,
      Category.assoc, SSet.yonedaEquiv_comp, pt, SSet.yonedaEquiv_const]
  rw [← hz]
  have hu := FixedBeta.trivial_joint f g η ε β α z
  let := kan_tetrahedra f g η ε α β
  let : Fibration (FixedBeta.joint f g η ε β α z) :=
    (modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ hu)
  exact ⟨_, isFibrant_of_fibration (FixedBeta.joint f g η ε β α z), _, _,
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hu,
    FixedBeta.trivial_fromAlpha f g η ε β α z⟩

/-- Keep the right coordinate unchanged. The left one is induced using the
section. The resulting equivalence does not require a common extension. -/
theorem prescribed_paths {W : SSet.{v}} [W.KanComplex]
    (j : L ⟶ spaceOverTriangles f g η ε) (hj : j ≫ P ≫ fst L R = 𝟙 L)
    (r : R ⟶ W) (hr : HasSimplicialHomotopyInverse r) :
    HasSimplicialHomotopyInverse ((j ≫ q) ≫ r) ∧
    ∃ m : J ⟶ cylinderMappingFiber (r.app _ a) (((j ≫ q) ≫ r).app _ b),
      HasSimplicialHomotopyInverse m := by
  let := kanComplex_leftSpace f g η ε
  let := kanComplex_rightSpace f g η ε
  let := kan_tetrahedra f g η ε α β
  let := cylinderMappingFiber_kanComplex a ((j ≫ q).app _ b)
  let := cylinderMappingFiber_kanComplex (r.app _ a) (r.app _ ((j ≫ q).app _ b))
  obtain ⟨m, hm⟩ := (section_trace f g η ε α β j hj).direct
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hm
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (section_graph f g η ε α β j hj).2.1
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hr
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_cylinderMappingFiberMap r
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan r).2 hr)
      a ((j ≫ q).app _ b))
  have h : HasSimplicialHomotopyInverse (m ≫ cylinderMappingFiberMap r a ((j ≫ q).app _ b)) := by
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    rw [Functor.map_comp]
    infer_instance
  refine ⟨(isIso_toKanHomotopyCategory_map_iff_of_kan _).1 ?_, _, h⟩
  rw [Functor.map_comp]
  infer_instance

end

variable [Quasicategory (sHom X X)]
  (s : (eligibleUnitRepresentatives f g : SSet) ⟶ UnitChoices.obj f g)
  (hs : s ≫ UnitChoices.unit f g = 𝟙 _)
  (x : (eligibleUnitRepresentatives f g : SSet) _⦋0⦌)
  (y : (eligibleCounitRepresentatives f g : SSet) _⦋0⦌)

local notation "η" => edge f g (pt x)
local notation "ε" => counitEdge f g (pt y)
local notation "z" => NatTrans.app (s ≫ toCounit f g) _ x
local notation "W" => cylinderMappingFiber z y
local notation "L" => leftSpace f g η ε
local notation "R" => rightSpace f g η ε

include hs in
/-- Choose coordinates simultaneously for all prescribed
pairs, at the precise endpoints selected by the unit section and y. -/
theorem selected_prescribed_paths :
    ∃ (l : L ⟶ W) (r : R ⟶ W), HasSimplicialHomotopyInverse l ∧
      HasSimplicialHomotopyInverse r ∧
      ∀ (α : RightFiller f g η ε) (β : LeftFiller f g η ε),
        ∃ m : tetrahedra f g η ε α β ⟶
          cylinderMappingFiber (r.app _ (rightVertexEquiv f g η ε α))
            (l.app _ (leftVertexEquiv f g η ε β)), HasSimplicialHomotopyInverse m := by
  let := eligibleCounitRepresentatives_kanComplex f g
  let := cylinderMappingFiber_kanComplex z y
  obtain ⟨l, r, hl, hr, _⟩ := selected_paths f g s hs x y
  by_cases h : Nonempty (RightFiller f g η ε × LeftFiller f g η ε)
  swap
  · exact ⟨l, r, hl, hr, fun α β ↦ (h ⟨α, β⟩).elim⟩
  obtain ⟨α₀, β₀⟩ := h
  obtain ⟨j, _, hj, _⟩ := exists_coherentSection_of_rlp_monomorphisms
    (trivial_leftProjection f g η ε α₀ β₀)
  exact ⟨_, r, (prescribed_paths f g η ε α₀ β₀ j hj r hr).1, hr,
    fun α β ↦ (prescribed_paths f g η ε α β j hj r hr).2⟩

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage
