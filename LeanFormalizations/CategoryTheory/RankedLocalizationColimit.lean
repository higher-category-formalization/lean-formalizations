module

public import LeanFormalizations.CategoryTheory.EnrichedLowerCharts
public import LeanFormalizations.CategoryTheory.ConnectedChartAttachments
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# A sufficient support condition for ranked enriched localization

In [HTT Remark A.3.5.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=912)
the marks at `a` are precisely the original classifiers landing in the full
subcategory of ranks at most `a`. An initial off-order Hom need not lack a
tensor-unit element. Here each marked classifier is required to have nonempty
connected support. For a two-object classifier and an ordered transition mark,
the target rank is its first occurrence, as needed for the transition marks in
Definition A.3.5.11. This is a strict pushout/colimit statement, not a claim
about homotopy colimits or the unrestricted remark.
-/

public section
open CategoryTheory Limits EnrichedCategory MonoidalCategory

universe w v u k t
namespace LeanFormalizations.RankedLocalizationColimit

open EnrichedLowerCharts
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] strictCategory
variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {R : Type w} [PartialOrder R] {A E C : EnrichedCat.{v,u,k} V}
  (r : C → R) {W : Type t} (ψ : W → (A ⟶ C))

/-- Landing in a full chart is a condition on *all* object images of this classifier. -/
abbrev Visible (a : R) (i : W) := ∀ x, r ((ψ i).obj x) ≤ a

/-- The actual restricted classifier, with unchanged Hom maps. -/
@[expose] def restrict (a : R) (i : W) (h : Visible r ψ a i) : A ⟶ chart r a where
  obj x := ⟨(ψ i).obj x,h x⟩
  map := (ψ i).map
  map_id := (ψ i).map_id
  map_comp := (ψ i).map_comp

theorem restrict_inc (a : R) (i : W) (h : Visible r ψ a i) : restrict r ψ a i h ≫ inc r a = ψ i :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) (fun _ _ ↦ (Category.comp_id _).trans (Category.comp_id _))

theorem visible_iff (a : R) (i : W) : Visible r ψ a i ↔ ∃ g : A ⟶ chart r a, g ≫ inc r a = ψ i := by
  refine ⟨fun h ↦ ⟨_,restrict_inc r ψ a i h⟩, ?_⟩
  rintro ⟨g,hg⟩ x
  have eq : (g.obj x).val = (ψ i).obj x := congrArg (fun F : A ⟶ C ↦ F.obj x) hg
  exact eq ▸ (g.obj x).property

def marks : ConnectedChartAttachments.Marks (cocone r) ψ where
  visible := Visible r ψ
  upwards h v x := (v x).trans h
  atChart a i := restrict r ψ a i.val i.property
  transition _ _ := EnrichedFunctor.ext V (fun _ ↦ rfl) (fun _ _ ↦ (Category.comp_id _).trans (Category.comp_id _))
  original a i := restrict_inc r ψ a i.val i.property

section Endpoints
variable (x y : A) (cover : ∀ z : A, z = x ∨ z = y) (ordered : ∀ i, r ((ψ i).obj x) ≤ r ((ψ i).obj y))

include cover ordered in
/-- The principal support formula applies independently to each index, including repeated marks. -/
theorem visible_iff_target (a : R) (i : W) : Visible r ψ a i ↔ r ((ψ i).obj y) ≤ a := by
  refine ⟨fun h ↦ h y, fun hy z ↦ ?_⟩
  rcases cover z with rfl | rfl
  · exact (ordered i).trans hy
  · exact hy

include cover ordered in
theorem connected_of_ordered (i : W) : IsConnected ((marks r ψ).Support i) :=
  ConnectedChartAttachments.connected_of_birth _ i (r ((ψ i).obj y))
    (fun a ↦ visible_iff_target r ψ x y cover ordered a i)
end Endpoints

variable (j : A ⟶ E)
  [HasPushouts (EnrichedCat.{v,u,k} V)] [HasCoproductsOfShape W (EnrichedCat.{v,u,k} V)]
  [∀ a, HasCoproductsOfShape ((marks r ψ).Index a) (EnrichedCat.{v,u,k} V)]

/-- The comparison has point the original global simultaneous attachment. -/
abbrev comparison := ConnectedChartAttachments.cocone (marks r ψ) j

variable [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  (off : ∀ x y : C, ¬ r x ≤ r y → IsInitial (x ⟶[V] y))

/-- Positive comparison: strict initiality controls the unmarked enriched colimit;
inhabited connected occurrence categories control the interval legs. -/
def isColimit [∀ i, IsConnected ((marks r ψ).Support i)] : IsColimit (comparison r ψ j) :=
  ConnectedChartAttachments.isColimit (marks r ψ) j (EnrichedLowerCharts.isColimit r off)

variable (x y : A) (cover : ∀ z : A, z = x ∨ z = y) (ordered : ∀ i, r ((ψ i).obj x) ≤ r ((ψ i).obj y))

include cover ordered in
/-- With ordered endpoints the connected-support condition follows, without directedness. -/
def isColimit_of_ordered : IsColimit (comparison r ψ j) := by
  let _ := connected_of_ordered r ψ x y cover ordered
  exact isColimit r ψ j off

end
end LeanFormalizations.RankedLocalizationColimit
