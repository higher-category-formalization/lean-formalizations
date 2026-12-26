module

public import LeanFormalizations.InfinityCosmos.RightTrianglePathCriterion
public import LeanFormalizations.Quasicategories.CartesianCoherentSlicePath
import all LeanFormalizations.Quasicategories.CartesianCoherentSlicePath
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
import all LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.KanReflection

/-!
# From a prescribed right triangle to the triangle of an auxiliary lift

The computational rule of [A2 lifts §2](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md)
starts at α. The finite extension construction goes the other way.
Keep a coherent interval over each trace and exchange its two endpoints.
Neither direction requires the joint extension space to be inhabited.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Limits MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.Quasicategories.CoherentTrace

noncomputable section

variable {Q : SSet.{v}} (x y : Q _⦋0⦌)

local notation "j" => cylinderMappingFiberInclusion

abbrev space := pullback ((pre (SSet.yonedaEquiv.symm coherentIso.hom.edge)).app Q) (j x y)
abbrev diagram : space x y ⟶ (ihom coherentIso.{v}).obj Q := pullback.fst _ _
abbrev forward : space x y ⟶ cylinderMappingFiber x y := pullback.snd _ _

private theorem flip_twice (Q : SSet.{v}) :
    (pre coherentEndpointSwap.hom).app Q ≫ (pre coherentEndpointSwap.hom).app Q = 𝟙 _ := by
  change (pre coherentEndpointSwap.hom ≫ pre coherentEndpointSwap.hom).app Q = _
  rw [← pre_map, show coherentEndpointSwap.{v}.hom ≫ coherentEndpointSwap.hom = 𝟙 _ from
    coherentEndpointSwap.hom_inv_id, pre_id]
  rfl

private theorem flip_vertex (i : Fin 2) :
    ((SSet.yonedaEquiv.symm (coherentIso.hom.{v}).edge) ≫ coherentEndpointSwap.hom).app _
      (stdSimplex.obj₀Equiv.symm i) =
      (SSet.yonedaEquiv.symm (coherentIso.hom.{v}).edge).app _
        (stdSimplex.obj₀Equiv.symm (if i = 0 then 1 else 0)) := by
  have h := congrArg SSet.yonedaEquiv sourceInclusion_comp_coherentEndpointSwap.{v}
  rw [SSet.yonedaEquiv_comp, coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_const,
    SSet.yonedaEquiv_const] at h
  fin_cases i
  · exact h
  · exact (congrArg (coherentEndpointSwap.hom.app _) h.symm).trans
      (congrFun (congrArg (fun f ↦ f.app (Opposite.op ⦋0⦌)) coherentEndpointSwap.hom_inv_id)
        coherentIso.x₀)

private theorem swap_endpoint (Q : SSet.{v}) (i : Fin 2) :
    (pre coherentEndpointSwap.hom).app Q ≫
      (pre (SSet.yonedaEquiv.symm (coherentIso.hom.{v}).edge)).app Q ≫ arrowEndpoint Q i =
      (pre (SSet.yonedaEquiv.symm (coherentIso.hom.{v}).edge)).app Q ≫
        arrowEndpoint Q (if i = 0 then 1 else 0) := by
  rw [← Category.assoc, ← NatTrans.comp_app, ← pre_map]
  have eval (k : (Δ[1] : SSet.{v}) ⟶ coherentIso.{v}) (a : Fin 2) :
      (pre k).app Q ≫ arrowEndpoint Q a =
        CartesianMonoidalCategory.lift (SSet.const (k.app _ (stdSimplex.obj₀Equiv.symm a)))
          (𝟙 ((ihom coherentIso.{v}).obj Q)) ≫ (ihom.ev coherentIso.{v}).app Q := by
    rw [← curry_uncurry ((pre k).app Q), curry_arrowEndpoint, uncurry_pre, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  rw [eval, eval, flip_vertex]

local notation "P" => NatTrans.app (pre (SSet.yonedaEquiv.symm (SSet.Edge.edge coherentIso.hom))) Q
local notation "S" => NatTrans.app (pre (Iso.hom coherentEndpointSwap)) Q

set_option backward.isDefEq.respectTransparency false in
private theorem reversed_endpoints :
    (diagram x y ≫ S ≫ P) ≫ arrowEndpoints Q = SSet.const (Y := Q ⊗ Q) (y, x) := by
  have h : diagram x y ≫ P = forward x y ≫ j x y := pullback.condition
  have a (i : Fin 2) : (diagram x y ≫ S ≫ P) ≫ arrowEndpoint Q i =
      SSet.const (if i = 0 then y else x) := by
    rw [Category.assoc, Category.assoc, swap_endpoint, ← Category.assoc, h, Category.assoc,
      inclusion_endpoint, SSet.comp_const]
    fin_cases i <;> rfl
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_fst, a]
    rfl
  · rw [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_snd, a]
    rfl

private def backward : space x y ⟶ cylinderMappingFiber y x :=
  pullback.lift (diagram x y ≫ S ≫ P) (stdSimplex.isTerminalObj₀.from _)
    (by rw [reversed_endpoints]; rfl)

set_option backward.isDefEq.respectTransparency false in
private def turn : space x y ⟶ space y x :=
  pullback.lift (diagram x y ≫ S) (backward x y) (by
    rw [Category.assoc, backward, cylinderMappingFiberInclusion, pullback.lift_fst])

private theorem turn_diagram : turn x y ≫ diagram y x = diagram x y ≫ S :=
  pullback.lift_fst _ _ _

private theorem twice : turn x y ≫ turn y x = 𝟙 _ := by
  have h : (turn x y ≫ turn y x) ≫ diagram x y = 𝟙 (space x y) ≫ diagram x y := by
    rw [Category.assoc, turn_diagram, ← Category.assoc, turn_diagram, Category.assoc,
      flip_twice, Category.comp_id, Category.id_comp]
  apply pullback.hom_ext
  · exact h
  · apply pullback.hom_ext
    · change ((_ ≫ _) ≫ forward x y) ≫ j x y = (_ ≫ forward x y) ≫ j x y
      rw [Category.assoc (_ ≫ _), Category.assoc (𝟙 _), forward, ← pullback.condition,
        ← Category.assoc, ← Category.assoc (𝟙 _)]
      exact congrArg (· ≫ P) h
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Reverse the whole coherent diagram, exchanging its fixed endpoints. -/
def swap : space x y ≅ space y x := ⟨turn x y, turn y x, twice x y, twice y x⟩

def reverse : space x y ⟶ cylinderMappingFiber y x := (swap x y).hom ≫ forward y x

theorem restrictions :
    forward x y ≫ j x y = diagram x y ≫ P ∧
    reverse x y ≫ j y x = diagram x y ≫ S ≫ P := by
  refine ⟨pullback.condition.symm, ?_⟩
  change (turn x y ≫ forward y x) ≫ j y x = _
  rw [Category.assoc, forward, ← pullback.condition, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ P) (turn_diagram x y)

variable [Q.KanComplex]

theorem trivial_forward : (monomorphisms SSet.{v}).rlp (forward x y) :=
  (monomorphisms SSet).rlp.pullback_snd _ _
    (anodyneExtensions_coherentIso_forwardEdge.rlp_pre (Q := Q))

theorem trivial_reverse : (monomorphisms SSet.{v}).rlp (reverse x y) :=
  (monomorphisms SSet).rlp.comp_mem _ _ (rlp_of_isIso _ (swap x y).hom) (trivial_forward y x)

end

end LeanFormalizations.Quasicategories.CoherentTrace

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage.FixedBeta

open HomotopyTwoCategory Quasicategories JointTetrahedron SimplicialCategory

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
local notation "V" => SimplicialCategory.homEquiv'
variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)] [Quasicategory (sHom Y Y)]
  (β : LeftFiller f g η ε) (α : RightFiller f g η ε)
  (z : (space f g η ε β).obj (Opposite.op ⦋0⦌))

local notation "p" => right f g η ε β
local notation "a" => rightVertexEquiv f g η ε α
local notation "J" => tetrahedra f g η ε α β
local notation "r" => rightPath f g η ε β α z
local notation "u₀" => CoherentTrace.forward ((NatTrans.app p _) z) a

/-- Retain the auxiliary lift over β and a coherent extension of its projected trace. -/
abbrev traces := Limits.pullback r u₀

def joint : traces f g η ε β α z ⟶ J :=
  Limits.pullback.fst r u₀ ≫ endpoint f g η ε β α z

/-- From the prescribed α to the right triangle of z, relative to all edges. -/
def fromAlpha : traces f g η ε β α z ⟶ cylinderMappingFiber a ((p).app _ z) :=
  Limits.pullback.snd r u₀ ≫ CoherentTrace.reverse _ _

theorem trivial_joint : (monomorphisms SSet.{v}).rlp (joint f g η ε β α z) := by
  let := kanComplex_rightSpace f g η ε
  exact (monomorphisms SSet).rlp.comp_mem _ _
    ((monomorphisms SSet).rlp.pullback_fst _ _ (CoherentTrace.trivial_forward _ _))
    (trivial_endpoint f g η ε β α z)

theorem trivial_fromAlpha : (monomorphisms SSet.{v}).rlp (fromAlpha f g η ε β α z) := by
  let := kanComplex_rightSpace f g η ε
  exact (monomorphisms SSet).rlp.comp_mem _ _
    ((monomorphisms SSet).rlp.pullback_snd _ _ (trivial_trace f g η ε β α z))
    (CoherentTrace.trivial_reverse _ _)

/-- A joint extension exists exactly when the indicated path exists. -/
theorem fromAlpha_iff :
    Nonempty ((J) _⦋0⦌) ↔ Nonempty ((rightSpace f g η ε).Edge a ((p).app _ z)) := by
  obtain ⟨i, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms
    (trivial_joint f g η ε β α z)
  obtain ⟨k, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms
    (trivial_fromAlpha f g η ε β α z)
  let c := cylinderMappingFiberVertexEquiv a ((p).app _ z)
  exact ⟨fun ⟨x⟩ ↦ ⟨c ((i ≫ fromAlpha f g η ε β α z).app _ x)⟩,
    fun ⟨y⟩ ↦ ⟨(k ≫ joint f g η ε β α z).app _ (c.symm y)⟩⟩

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage.FixedBeta
