module

public import LeanFormalizations.CategoryTheory.RankedLocalizationColimit
public import LeanFormalizations.Quasicategories.WalkingInversion
public import LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

/-!
# Why arbitrary simplicial marks have principal support

Unlike the initial module, the empty simplicial set has no vertices. A map
to the empty object even in the Kan homotopy category forces actual initiality:
represent it on replacements, then retract the replacement of the empty Kan
complex. Consequently an original marked walking arrow is visible first at
the rank of its target, with no need to assume an ordering on the marks.
-/

public section
open CategoryTheory Limits MonoidalCategory EnrichedCategory Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen
universe u w t
namespace LeanFormalizations.Quasicategories.SimplicialLowerChartLocalization

open RightMappingComparison SimplicialWalkingArrow WalkingInversion RankedLocalizationColimit
attribute [local instance] EnrichedLowerCharts.strictCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

abbrev void := (SimplicialObject.const (Type u)).obj PEmpty.{u+1}

private theorem kanVoid : SSet.KanComplex void.{u} := by
  let ht : IsTerminal (C := SSet.{u}) ((Functor.const _).obj PUnit) := Functor.isTerminalConst _ Types.isTerminalPUnit
  exact (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (ht.from _) ht).2 (fibration_of_const _)

/-- Any weakly empty Hom in this Kan-homotopy sense is *strictly* initial. -/
def initial_of_hom_to_void {X : SSet.{u}} (h : Nonempty (toKanHomotopyCategory.obj X ⟶ toKanHomotopyCategory.obj void)) : IsInitial X := by
  let _ := kanVoid.{u}
  let p := (hasSimplicialHomotopyInverse_kanReplacementUnit void.{u}).choose
  have ex : Nonempty (X ⟶ void.{u}) := by
    obtain ⟨k⟩ := h
    induction k using Quot.inductionOn with
    | _ g => exact ⟨kanReplacementUnit.app X ≫ g ≫ p⟩
  let k := ex.some
  let impossible (n) (a : X.obj n) : False := (k.app n a).elim
  let out (Y : SSet.{u}) : X ⟶ Y :=
    { app := fun n ↦ ↾fun a ↦ (impossible n a).elim
      naturality := fun n _ _ ↦ ConcreteCategory.hom_ext _ _ (fun a ↦ (impossible n a).elim) }
  apply IsInitial.ofUniqueHom out
  intro Y f; apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a; exact (impossible n a).elim

/-- Here an isomorphism to the empty object in the Kan homotopy category is
equivalent to strict initiality, not an additional assumption on the Hom. -/
theorem weakly_empty_iff (X : SSet.{u}) : Nonempty (toKanHomotopyCategory.obj X ≅ toKanHomotopyCategory.obj void) ↔
    Nonempty (IsInitial X) := by
  refine ⟨fun ⟨e⟩ ↦ ⟨initial_of_hom_to_void ⟨e.hom⟩⟩, ?_⟩
  rintro ⟨h⟩
  let z := initial_of_hom_to_void (X := void.{u}) ⟨𝟙 _⟩
  exact ⟨toKanHomotopyCategory.mapIso (h.uniqueUpToIso z)⟩

variable {R : Type w} [PartialOrder R] {C : SCat.{u}} (r : C → R) {W : Type t} (ψ : W → (ArrowShape ⟶ C))

theorem ordered (off : ∀ x y : C, ¬ r x ≤ r y → IsInitial (x ⟶[SSet] y)) (i : W) :
    r ((ψ i).obj .source) ≤ r ((ψ i).obj .target) := by
  by_contra h
  let f : 𝟙_ SSet.{u} ⟶ void := (ψ i).map .source .target ≫ (off _ _ h).to _
  exact (f.app (op ⦋0⦌) PUnit.unit).elim

/-- In particular the strict global attachment computes the lower-chart colimit
for any marks of a simplicial category with weakly empty off-order Homs. -/
def isColimit {E : SCat.{u}} (j : ArrowShape ⟶ E) [HasPushouts SCat.{u}] [HasCoproductsOfShape W SCat.{u}]
    [∀ a, HasCoproductsOfShape ((marks r ψ).Index a) SCat.{u}]
    (off : ∀ x y : C, ¬ r x ≤ r y → Nonempty
      (toKanHomotopyCategory.obj (x ⟶[SSet] y) ⟶ toKanHomotopyCategory.obj void)) :
    IsColimit (comparison r ψ j) := by
  let init x y h := initial_of_hom_to_void (off x y h)
  apply isColimit_of_ordered r ψ j init (.source) (.target) _ (ordered r ψ init)
  rintro (⟨⟩ | ⟨⟩); exacts [Or.inl rfl, Or.inr rfl]

end
end LeanFormalizations.Quasicategories.SimplicialLowerChartLocalization
