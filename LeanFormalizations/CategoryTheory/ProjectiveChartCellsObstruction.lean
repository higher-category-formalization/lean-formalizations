module

public import LeanFormalizations.CategoryTheory.ProjectiveChartCellsAttachment
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Types.Pushouts
public import Mathlib.CategoryTheory.IsConnected
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# Connected support need not give projective lifting

The nonempty subsets of two colors form a cospan. A single index is present at both
incomparable singletons and their union. The diagram of available colors projects
surjectively onto the constant point at every rank, but has no compatible choice of a
color. The failure occurs for the actual copowers of the inclusion of the empty set.
This tests the lifting step, not the existence of the strict chart colimit in HTT A.3.5.8.
-/

@[expose] public section
open CategoryTheory Limits
namespace LeanFormalizations.ProjectiveChartCells.Obstruction
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The connected three-stage poset. -/
abbrev Rank := {a : Set Bool // a.Nonempty}
def single (k : Bool) : Rank := ⟨{k}, k, Set.mem_singleton _⟩
def tip : Rank := ⟨Set.univ, false, Set.mem_univ _⟩
def above (a : Rank) : a ⟶ tip := homOfLE (Set.subset_univ _)

/-- This one mark is visible everywhere. Connectedness is not what fails. -/
theorem connected : IsConnected Rank := by
  let _ : Nonempty Rank := ⟨tip⟩
  apply IsConnected.of_constant_of_preserves_morphisms
  intro α F h a b; exact (h (above a)).trans (h (above b)).symm

abbrev labels : Rank ⥤ Type := (Functor.const Rank).obj Unit
abbrev addPoint : (Empty : Type) ⟶ Unit := ↾Empty.elim

/-- The colors available at a stage include into the colors at later stages. -/
def colors : Rank ⥤ Type where
  obj a := a.val
  map f := ↾fun c ↦ ⟨c.val, leOfHom f c.property⟩

def forgetColor : colors ⟶ labels where app _ := ↾fun _ ↦ ()

theorem onto : (MorphismProperty.epimorphisms (Type 0)).functorCategory Rank forgetColor := by
  intro a
  apply (epi_iff_surjective _).2
  rintro ⟨⟩; obtain ⟨k,h⟩ := a.property; exact ⟨⟨k,h⟩,rfl⟩

/-- Adding a single fresh point lifts against any surjection of sets. -/
theorem addPoint_llp : (MorphismProperty.epimorphisms (Type 0)).llp addPoint := by
  intro A B p hp
  constructor; intro u v sq
  obtain ⟨a,ha⟩ := (epi_iff_surjective p).1 hp (v ())
  refine CommSq.HasLift.mk' ⟨↾fun _ ↦ a, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext; intro e; exact e.elim
  · apply ConcreteCategory.hom_ext; rintro ⟨⟩; exact ha

/-- All components of the copower map lift, with no constraint on the rank. -/
theorem pointwise (a : Rank) : (MorphismProperty.epimorphisms (Type 0)).llp ((cell labels addPoint).app a) := by
  intro A B p hp
  have : ∀ _ : labels.obj a, HasLiftingProperty addPoint p := fun _ ↦ addPoint_llp p hp
  exact inferInstanceAs (HasLiftingProperty (Limits.Sigma.map (fun _ : labels.obj a ↦ addPoint)) p)

/-- With an empty attaching source there is a unique old mark in each chart. -/
def emptyLeg : copies labels Empty ⟶ colors :=
  markMap (fun _ _ ↦ ↾Empty.elim) (fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun e ↦ e.elim)
private def pointLeg : copies labels Unit ⟶ labels :=
  markMap (fun _ _ ↦ 𝟙 Unit) (fun _ _ ↦ rfl)

/-- Two individually forced singleton choices have incompatible images at the union. -/
theorem no_choice (l : copies labels Unit ⟶ colors) : False := by
  let pick (a : Rank) : colors.obj a := l.app a (ι labels Unit a () ())
  have same (k : Bool) : (pick tip).val = k := by
    let a := single k
    let f := above a
    have e := congrArg (ι labels Unit a () ≫ ·) (l.naturality f)
    rw [ι_map_assoc] at e
    have e' : pick tip = colors.map f (pick a) := ConcreteCategory.congr_hom e ()
    exact (congrArg Subtype.val e').trans (pick a).property
  exact Bool.false_ne_true ((same false).symm.trans (same true))

theorem no_diagonal : ¬ HasLiftingProperty (cell labels addPoint) forgetColor := by
  intro h
  have sq : CommSq emptyLeg (cell labels addPoint) forgetColor pointLeg := by
    constructor
    ext a : 2
    apply ConcreteCategory.hom_ext; intro z
    exact Subsingleton.elim (α := Unit) _ _
  exact no_choice sq.lift

/-- The projective class is strictly stronger than the componentwise class in this test. -/
theorem not_projective : ¬ ((MorphismProperty.epimorphisms (Type 0)).functorCategory Rank).llp
    (cell labels addPoint) := fun h ↦ no_diagonal (h forgetColor onto)

theorem no_anchors : ¬ Nonempty (Anchors labels) := fun ⟨s⟩ ↦ not_projective (cell_llp s addPoint_llp)

/-- The moving original diagram of colors is projectively cofibrant in the lifting sense:
one lift at each singleton suffices for the color it supplies. -/
theorem colors_projective : ((MorphismProperty.epimorphisms (Type 0)).functorCategory Rank).llp
    (initial.to colors) := by
  intro U V p hp
  constructor; intro x y sq
  have lifts (k : Bool) := (epi_iff_surjective (p.app (single k))).1 (hp (single k))
    (y.app (single k) ⟨k,Set.mem_singleton k⟩)
  choose t ht using lifts
  let inc (a : Rank) (k : colors.obj a) : single k.val ⟶ a :=
    homOfLE (Set.singleton_subset_iff.2 k.property)
  let l : colors ⟶ U := {
    app a := ↾fun k ↦ U.map (inc a k) (t k.val)
    naturality {a b} f := by
      apply ConcreteCategory.hom_ext; intro k
      change U.map (inc b (colors.map f k)) (t k.val) = U.map f (U.map (inc a k) (t k.val))
      exact ConcreteCategory.congr_hom (U.map_comp (inc a k) f) (t k.val) }
  refine CommSq.HasLift.mk' ⟨l, initialIsInitial.hom_ext _ _, ?_⟩
  ext a : 2
  apply ConcreteCategory.hom_ext; intro k
  change p.app a (U.map (inc a k) (t k.val)) = y.app a k
  have e := ConcreteCategory.congr_hom (p.naturality (inc a k)) (t k.val)
  change p.app a (U.map (inc a k) (t k.val)) = V.map (inc a k) (p.app _ (t k.val)) at e
  rw [e, ht]
  exact (ConcreteCategory.congr_hom (y.naturality (inc a k)) ⟨k.val,Set.mem_singleton _⟩).symm

/-- Add the everywhere-visible point to the original nonconstant colors diagram. -/
abbrev attached := pushout emptyLeg (cell labels addPoint)

/-- Although the old diagram is projectively cofibrant, adding the unanchored point
can destroy that property: the new point would select incompatible colors. -/
theorem attached_not_projective : ¬ ((MorphismProperty.epimorphisms (Type 0)).functorCategory Rank).llp
    (initial.to attached) := by
  intro h
  let _ := h forgetColor onto
  let forget : attached ⟶ labels := { app _ := ↾fun _ ↦ () }
  have s : CommSq (initial.to colors) (initial.to attached) forgetColor forget :=
    ⟨initialIsInitial.hom_ext _ _⟩
  exact no_choice (pushout.inr emptyLeg (cell labels addPoint) ≫ s.lift)

end
end LeanFormalizations.ProjectiveChartCells.Obstruction
