module

public import LeanFormalizations.InfinityCosmos.OppositeAdjunctionFamilies
public import LeanFormalizations.InfinityCosmos.EligibleRepresentativePaths
public import LeanFormalizations.InfinityCosmos.CounitTriangleChoices
import all LeanFormalizations.InfinityCosmos.CounitTriangleChoices
import LeanFormalizations.Quasicategories.KanReplacement

/-!
# Both triangle spaces over the same eligible path space

In [A2 lifts §2](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md#2-which-data-can-be-prescribed),
fix actual reference triangles of *Elements* Definition 2.1.1 over e.
For a second eligible counit ε the left and right triangle spaces are
compared separately to paths from e to ε inside the eligible subcomplex.
The independent product uses two copies of the path space. We do not
identify any restriction from coherent diagrams with a diagonal here.
-/

public section

open CategoryTheory SimplicialCategory SSet Limits MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.CommonCounit

open Quasicategories MonoidalCategory
open HomotopyTwoCategory AdjunctionTriangles CounitChoices ContractibleLegPaths

universe v u

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
local notation "V" => SimplicialCategory.homEquiv'
variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (e ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  [Quasicategory (sHom Y Y)] [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)]
local notation "W" => (eligibleCounitRepresentatives f g : SSet)
local notation "p" => CounitChoices.counit f g η

/-- Start at the actual right triangle α. Read a triangle over ε at the
other endpoint and project the whole path to the counits. -/
theorem triangle_paths (α : RightFiller f g η e) (β : LeftFiller f g η e)
    (hc : ∃ adj : Bicategory.Adjunction f g, adj.counit = edgeTwoCell ε) :
    ∃ (x y : W _⦋0⦌) (a : (obj f g η) _⦋0⦌),
      pt x.val = Transpose.vertex e ∧ pt y.val = Transpose.vertex ε ∧ (p).app _ a = x.val ∧
      a = SSet.yonedaEquiv (SSet.yonedaEquiv.symm (rightVertexEquiv f g η e α) ≫
        (CounitChoices.fiber f g η e).choose) ∧
      ∃ (l : PathsToFiber.obj p y.val a ⟶ rightSpace f g η ε)
        (r : PathsToFiber.obj p y.val a ⟶ cylinderMappingFiber x y),
        HasSimplicialHomotopyInverse l ∧ (monomorphisms SSet).rlp r ∧
        l ≫ (CounitChoices.fiber f g η ε).choose =
          PathsToFiber.path p y.val a ≫ fixedSourceArrowsTarget a ∧
        ∀ {T : SSet.{v}} (u : T ⟶ PathsToFiber.obj p y.val a),
          (cylinderMappingFiberHomEquiv x y (u ≫ r)).val ≫ (eligibleCounitRepresentatives f g).ι =
            (fixedSourceArrowsHomEquiv a (u ≫ PathsToFiber.path p y.val a)).val ≫ p := by
  obtain ⟨adj, hu, he⟩ := (exists_adjunction_iff f g η e).mpr ⟨β, α⟩
  let x : W _⦋0⦌ := ⟨_, (mem_eligibleCounitRepresentatives_iff f g e).mpr ⟨adj, he⟩⟩
  let y : W _⦋0⦌ := ⟨_, (mem_eligibleCounitRepresentatives_iff f g ε).mpr hc⟩
  have hx : pt x.val = Transpose.vertex e := by
    apply SSet.yonedaEquiv.injective
    rw [pt, SSet.yonedaEquiv_const, edge_vertex]
  have hy : pt y.val = Transpose.vertex ε := by
    apply SSet.yonedaEquiv.injective
    rw [pt, SSet.yonedaEquiv_const, edge_vertex]
  let j := (CounitChoices.fiber f g η e).choose
  have sj := (CounitChoices.fiber f g η e).choose_spec.2
  let z := SSet.yonedaEquiv.symm (rightVertexEquiv f g η e α) ≫ j
  have h : z ≫ p = pt x.val := by
    unfold z j
    rw [Category.assoc, sj.w, ← hx, pt, ← Category.assoc, SSet.comp_const]
  let a := SSet.yonedaEquiv z
  have ha : (p).app _ a = x.val := by
    unfold a
    rw [← SSet.yonedaEquiv_comp, h, pt, SSet.yonedaEquiv_const]
  refine ⟨x, y, a, hx, hy, ha, rfl, ?_⟩
  let k := (CounitChoices.fiber f g η ε).choose
  have sk := (CounitChoices.fiber f g η ε).choose_spec.2
  change IsPullback k (stdSimplex.isTerminalObj₀.from _) p (Transpose.vertex ε) at sk
  rw [← hy] at sk
  let : (counitMappingFiber f g).KanComplex := cylinderMappingFiber_kanComplex _ _
  let := eligibleCounitRepresentatives_fibration f g
  let := fibration_counit f g η
  have eq := hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    (CounitChoices.contractible f g η ⟨adj, hu⟩)
  exact fiber_selected_paths (eligibleCounitRepresentatives f g).ι
    p a x y ha eq k sk

/-- A comparison through a Kan complex, with a trivial fibration to the path space. -/
def Span (X Y : SSet.{v}) : Prop :=
  ∃ (A : SSet.{v}) (_ : A.KanComplex) (l : A ⟶ X) (r : A ⟶ Y),
    HasSimplicialHomotopyInverse l ∧ (monomorphisms SSet).rlp r

private theorem via_iso {A B X Y : SSet.{v}} [A.KanComplex] [B.KanComplex]
    [X.KanComplex] (i : B ≅ X) (l : A ⟶ X) (r : A ⟶ Y)
    (hl : HasSimplicialHomotopyInverse l) (hr : (monomorphisms SSet).rlp r) :
    Span B Y :=
  ⟨A, inferInstance, l ≫ i.inv, r, hasSimplicialHomotopyInverse_of_iso_square l _
    (𝟙 _) i.inv (Category.id_comp _).symm hl, hr⟩

local notation "F" => opOneCell g
local notation "G" => opOneCell f

private theorem pt_inj {Z : SSet.{v}} {a b : Z _⦋0⦌} (h : pt a = pt b) : a = b := by
  simpa only [pt, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h

/-- The two triangle spaces use identical endpoints in the eligible subcomplex. -/
theorem both_paths (α : RightFiller f g η e) (β : LeftFiller f g η e)
    (hc : ∃ adj : Bicategory.Adjunction f g, adj.counit = edgeTwoCell ε) :
    ∃ (x y : W _⦋0⦌), pt x.val = Transpose.vertex e ∧ pt y.val = Transpose.vertex ε ∧
      Span (rightSpace f g η ε) (cylinderMappingFiber x y) ∧
      Span (leftSpace f g η ε) (cylinderMappingFiber x y) := by
  obtain ⟨x, y, a, hx, hy, _, _, l, r, hl, hr, _⟩ := triangle_paths f g η e ε α β hc
  let := fibration_counit f g η
  let := CounitChoices.kan f g η
  refine ⟨x, y, hx, hy, ⟨_, PathsToFiber.kan p y.val a, l, r, hl, hr⟩, ?_⟩
  obtain ⟨adj, hh⟩ := hc
  let : Quasicategory (sHom (Opposite.op Y) (Opposite.op X)) := inferInstanceAs (Quasicategory (sHom X Y))
  let : Quasicategory (sHom (Opposite.op X) (Opposite.op Y)) := inferInstanceAs (Quasicategory (sHom Y X))
  let : Quasicategory (sHom (Opposite.op Y) (Opposite.op Y)) := inferInstanceAs (Quasicategory (sHom Y Y))
  obtain ⟨u, v, b, hu, hv, _, _, m, n, hm, hn, _⟩ :=
    triangle_paths F G η e ε (leftFillerOpposite f g η e β) (rightFillerOpposite f g η e α)
      ⟨opAdjunction adj, opposite_counit f g ε adj hh⟩
  let := fibration_counit F G η
  let := CounitChoices.kan F G η
  let := PathsToFiber.kan (CounitChoices.counit F G η) v.val b
  let := kanComplex_leftSpace f g η ε
  let := kanComplex_rightSpace F G η ε
  have h₀ : u.val = x.val := pt_inj (hu.trans hx.symm)
  have h₁ : v.val = y.val := pt_inj (hv.trans hy.symm)
  have eq : cylinderMappingFiber u v ≅ cylinderMappingFiber x y := by
    let := eligibleCounitPaths F G u v
    let := eligibleCounitPaths f g x y
    refine asIso (cylinderMappingFiberMap (eligibleCounitRepresentatives F G).ι u v) ≪≫
      ?_ ≪≫ (asIso (cylinderMappingFiberMap (eligibleCounitRepresentatives f g).ι x y)).symm
    change cylinderMappingFiber u.val v.val ≅ cylinderMappingFiber x.val y.val
    exact eqToIso (by rw [h₀, h₁]; rfl)
  exact via_iso (leftOpposite f g η ε) m (n ≫ eq.hom) hm
    ((monomorphisms SSet).rlp.comp_mem _ _ hn (rlp_of_isIso _ _))



theorem Span.direct {P Q : SSet.{v}} [P.KanComplex] [Q.KanComplex] (h : Span P Q) :
    ∃ k : P ⟶ Q, HasSimplicialHomotopyInverse k := by
  obtain ⟨A, hA, l, r, ⟨s, h₀, h₁⟩, hr⟩ := h
  let : IsIso (toKanHomotopyCategory.map s) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).mpr ⟨l, h₁, h₀⟩
  let : IsIso (toKanHomotopyCategory.map r) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).mpr
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms r hr)
  refine ⟨s ≫ r, (isIso_toKanHomotopyCategory_map_iff_of_kan _).mp ?_⟩
  rw [Functor.map_comp]
  infer_instance

local notation "L" => leftSpace f g η ε
local notation "R" => rightSpace f g η ε

/-- Two independent triangle choices give a product of paths with the
same endpoints. The first factor is the triangle at f. -/
theorem product (α : RightFiller f g η e) (β : LeftFiller f g η e)
    (hc : ∃ adj : Bicategory.Adjunction f g, adj.counit = edgeTwoCell ε) :
    ∃ (x y : W _⦋0⦌), pt x.val = Transpose.vertex e ∧ pt y.val = Transpose.vertex ε ∧
      ∃ (l : L ⟶ cylinderMappingFiber x y) (r : R ⟶ cylinderMappingFiber x y),
        HasSimplicialHomotopyInverse l ∧ HasSimplicialHomotopyInverse r ∧
        HasSimplicialHomotopyInverse (l ⊗ₘ r) := by
  obtain ⟨x, y, hx, hy, hr, hl⟩ := both_paths f g η e ε α β hc
  let := eligibleCounitRepresentatives_kanComplex f g
  let := cylinderMappingFiber_kanComplex x y
  let := kanComplex_rightSpace f g η ε
  let := kanComplex_leftSpace f g η ε
  obtain ⟨l, el⟩ := hl.direct
  obtain ⟨r, er⟩ := hr.direct
  exact ⟨x, y, hx, hy, l, r, el, er, hasSimplicialHomotopyInverse_binaryProduct l r el er⟩

/-- Choose the reference once for a given eligible unit. The comparison
then applies even to target counits with no compatible triangles. -/
theorem reference (h : ∃ a : Bicategory.Adjunction f g, a.unit = edgeTwoCell η) :
    ∃ x : W _⦋0⦌,
      ∀ (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))),
      (∃ a : Bicategory.Adjunction f g, a.counit = edgeTwoCell ε) →
      ∃ y : W _⦋0⦌, pt y.val = Transpose.vertex ε ∧
        Span (rightSpace f g η ε) (cylinderMappingFiber x y) ∧
        Span (leftSpace f g η ε) (cylinderMappingFiber x y) := by
  obtain ⟨d, ⟨β, α⟩⟩ := CounitChoices.witnesses f g η h
  obtain ⟨a, _, ha⟩ := (exists_adjunction_iff f g η d).mpr ⟨β, α⟩
  obtain ⟨x, _, hx, _⟩ := both_paths f g η d d α β ⟨a, ha⟩
  refine ⟨x, ?_⟩
  intro ε' hc
  obtain ⟨x', y, hx', hy, hr, hl⟩ := both_paths f g η d ε' α β hc
  have eq : x' = x := Subtype.ext (pt_inj (hx'.trans hx.symm))
  subst x'
  exact ⟨y, hy, hr, hl⟩

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.CommonCounit
