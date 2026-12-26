module

public import LeanFormalizations.InfinityCosmos.UnitSectionNaturality
public import LeanFormalizations.InfinityCosmos.EligibleRepresentativePaths
public import LeanFormalizations.Quasicategories.EdgeTransport
import LeanFormalizations.InfinityCosmos.RowZeroRepresentativeLifts
import all LeanFormalizations.Quasicategories.CylinderMappingFiber
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.KanHomotopyInverse

/-!
# Changing the selected counit across an enriched comparison

For adjunction-lifts §§2–3 the image of the selected counit need not
equal the counit selected in the second model. A section of the arrow
endpoint map over the comparison edge is a square whose other endpoint
stays fixed. Match its initial path strictly with the enriched image.
-/

public section

open CategoryTheory SimplicialCategory Limits MonoidalCategory
open SSet MorphismProperty HomotopicalAlgebra
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u w

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.UnitChoices

open HomotopyTwoCategory Quasicategories PrescribedTriangle

noncomputable section

namespace PathTransport

variable {A B : SSet.{v}} (r : A ⟶ B) (a y : A _⦋0⦌) (b : B _⦋0⦌)

/-- Evaluate the square at one end, retaining the named endpoint fiber. -/
def evaluate (d : Δ[1] ⟶ B ⊗ B) (i : Fin 2) (x z : B _⦋0⦌)
    (h : stdSimplex.δ i ≫ d = SSet.const (Y := B ⊗ B) (x, z)) :
    sectionSpace (arrowEndpoints B) d ⟶ cylinderMappingFiber x z :=
  edgeSectionEvaluation (arrowEndpoints B) d i ≫
    (eqToIso (congrArg (fun j ↦ Limits.pullback (arrowEndpoints B) j) h)).hom

private theorem trivial [B.KanComplex] (d : Δ[1] ⟶ B ⊗ B) (i : Fin 2) (x z : B _⦋0⦌)
    (h : stdSimplex.δ i ≫ d = SSet.const (Y := B ⊗ B) (x, z)) :
    (monomorphisms SSet).rlp (evaluate d i x z h) := by
  have hp : (leftFibrations ⊓ rightFibrations) (arrowEndpoints B) := by
    rw [← kanFibrations_eq_left_inf_right]
    exact (HomotopicalAlgebra.fibration_iff _).mp (fibration_arrowEndpoints B)
  unfold evaluate
  refine (monomorphisms SSet).rlp.comp_mem _ _ ?_
    (rlp_of_isIso _ (eqToIso (congrArg (fun j ↦ Limits.pullback (arrowEndpoints B) j) h)).hom)
  fin_cases i
  · exact rlp_monomorphisms_edgeSectionEvaluation_target_of_rightFibrations _ hp.2 _
  · exact rlp_monomorphisms_edgeSectionEvaluation_source _ hp.1 _

local notation "m" => cylinderMappingFiberMap r a y
local notation "z" => NatTrans.app r _ y
local notation "x" => NatTrans.app r _ a

/-- The span is the actual pullback over the initial path of a square. -/
theorem comparison [A.KanComplex] [B.KanComplex]
    (hm : HasSimplicialHomotopyInverse m) (d : Δ[1] ⟶ B ⊗ B)
    (h₀ : stdSimplex.δ 1 ≫ d = SSet.const (Y := B ⊗ B) (x, z))
    (h₁ : stdSimplex.δ 0 ≫ d = SSet.const (Y := B ⊗ B) (b, z)) :
    let p := evaluate d 1 x z h₀
    let q := evaluate d 0 b z h₁
    (monomorphisms SSet).rlp (pullback.fst m p) ∧
    HasSimplicialHomotopyInverse (pullback.snd m p ≫ q) ∧
    ((monomorphisms SSet).rlp r → (monomorphisms SSet).rlp (pullback.snd m p ≫ q)) := by
  intro p q
  have hp := trivial d 1 x z h₀
  have hq := trivial d 0 b z h₁
  have hf := (monomorphisms SSet).rlp.pullback_fst m p hp
  let := cylinderMappingFiber_kanComplex a y
  let := cylinderMappingFiber_kanComplex x z
  let := cylinderMappingFiber_kanComplex b z
  let : Fibration p := (modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ hp)
  let : Fibration (pullback.fst m p) := (modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ hf)
  let : (sectionSpace (arrowEndpoints B) d).KanComplex := isFibrant_of_fibration p
  let : (Limits.pullback m p).KanComplex := isFibrant_of_fibration (pullback.fst m p)
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_pullback_snd_of_fibration m p hm)
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan q).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hq)
  refine ⟨hf, (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 ?_, fun hr ↦
    (monomorphisms SSet).rlp.comp_mem _ _
      ((monomorphisms SSet).rlp.pullback_snd _ _ (rlp_cylinderMappingFiberMap a y hr)) hq⟩
  rw [Functor.map_comp]
  infer_instance

end PathTransport

open PathTransport

/-- Move the first endpoint by the section homotopy, with the second constant. -/
def boundary {A B : SSet.{v}} (H : A ⊗ coherentIso ⟶ B)
    (x : A _⦋0⦌) (z : B _⦋0⦌) : Δ[1] ⟶ B ⊗ B :=
  lift (lift (SSet.const x) (SSet.yonedaEquiv.symm coherentIso.hom.edge) ≫ H) (SSet.const z)

private theorem boundary_end {A B : SSet.{v}} (H : A ⊗ coherentIso ⟶ B)
    (x : A _⦋0⦌) (z : B _⦋0⦌) (i : Fin 2) (w : coherentIso.{v} _⦋0⦌)
    (h : stdSimplex.δ i ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge = SSet.const w) :
    stdSimplex.δ i ≫ boundary H x z = SSet.const (Y := B ⊗ B)
      ((lift (𝟙 _) (SSet.const w) ≫ H).app _ x, z) := by
  rw [boundary, CartesianMonoidalCategory.comp_lift, ← Category.assoc,
    CartesianMonoidalCategory.comp_lift, h, SSet.comp_const, SSet.comp_const]
  have k : (lift (SSet.const x) (SSet.const w) : Δ[0] ⟶ A ⊗ coherentIso) =
      SSet.const x ≫ lift (𝟙 _) (SSet.const w) := by
    rw [CartesianMonoidalCategory.comp_lift, Category.comp_id, SSet.comp_const]
  rw [k, Category.assoc, SSet.const_comp]
  rfl

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  [SimplicialCategory C] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D) {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  [Quasicategory (sHom X X)] [Quasicategory (sHom X Y)]
  [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]
  [Quasicategory (sHom (F.obj X) (F.obj X))] [Quasicategory (sHom (F.obj X) (F.obj Y))]
  [Quasicategory (sHom (F.obj Y) (F.obj X))] [Quasicategory (sHom (F.obj Y) (F.obj Y))]
  (hXX : categoricalEquivalences (F.map X X))
  (hXY : categoricalEquivalences (F.map X Y))
  (hYX : categoricalEquivalences (F.map Y X))
  (hYY : categoricalEquivalences (F.map Y Y))

local notation "Ff" => imageArrow F f
local notation "Fg" => imageArrow F g
local notation "k" => eligibleUnitRepresentativesMap F f g hXX hXY hYX hYY
local notation "r" => eligibleCounitRepresentativesMap F f g hXX hXY hYX hYY
local notation "U" => (eligibleUnitRepresentatives f g : SSet)
local notation "U'" => (eligibleUnitRepresentatives Ff Fg : SSet)
local notation "B" => (eligibleCounitRepresentatives Ff Fg : SSet)

/-- A single section homotopy supplies all the comparison squares.
The first projection forgets the square. The second reads its last path. -/
theorem selected_transport (s : U ⟶ obj f g) (t : U' ⟶ obj Ff Fg)
    (hs : s ≫ unit f g = 𝟙 _) (ht : t ≫ unit Ff Fg = 𝟙 _) :
    ∃ H : U ⊗ coherentIso ⟶ B,
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = (s ≫ toCounit f g) ≫ r ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = k ≫ t ≫ toCounit Ff Fg ∧
      ∀ (x : U _⦋0⦌) (y : (eligibleCounitRepresentatives f g : SSet) _⦋0⦌),
        let a := (s ≫ toCounit f g).app _ x
        let b := (k ≫ t ≫ toCounit Ff Fg).app _ x
        let z := (r).app _ y
        let d := boundary H x z
        let m := cylinderMappingFiberMap r a y
        ∃ (h₀ : stdSimplex.δ 1 ≫ d = SSet.const (Y := B ⊗ B) ((r).app _ a, z))
          (h₁ : stdSimplex.δ 0 ≫ d = SSet.const (Y := B ⊗ B) (b, z)),
          let p := evaluate d 1 ((r).app _ a) z h₀
          let q := evaluate d 0 b z h₁
          (monomorphisms SSet).rlp (pullback.fst m p) ∧
          HasSimplicialHomotopyInverse (pullback.snd m p ≫ q) ∧
          ((monomorphisms SSet).rlp r → (monomorphisms SSet).rlp (pullback.snd m p ≫ q)) := by
  obtain ⟨G, _, _, _, h, h'⟩ := section_comparison F f g hXX hXY hYX hYY s t hs ht
  let H := G ≫ toCounit Ff Fg
  refine ⟨H, h, h', ?_⟩
  intro x y a b z d m
  have e₀ := boundary_end H x z 1 coherentIso.x₀ (by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq, SSet.yonedaEquiv_symm_zero])
  have e₁ := boundary_end H x z 0 coherentIso.x₁ (by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq, SSet.yonedaEquiv_symm_zero])
  unfold H at e₀ e₁
  rw [h] at e₀
  rw [h'] at e₁
  let := eligibleCounitRepresentatives_kanComplex f g
  let := eligibleCounitRepresentatives_kanComplex Ff Fg
  exact ⟨e₀, e₁, PathTransport.comparison r a y b
    ((compareRepresentativePaths f g F hXX hXY hYX hYY).2.1 a y) d e₀ e₁⟩

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.UnitChoices
