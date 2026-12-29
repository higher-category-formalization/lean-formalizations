module

import LeanFormalizations.CategoryTheory.ConnectedChartAttachments
import LeanFormalizations.Quasicategories.SimplicialLowerChartLocalization
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Products.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-! A rank poset with two minima and two maxima and no common upper bound for
the maxima. A pair of incomparable endpoints is visible in two charts, yet
independent values on its fresh interval point obstruct descent. Repeated
marks born at a minimum have connected support and *distinct* fresh points. -/

open CategoryTheory Limits
open LeanFormalizations ConnectedChartAttachments
noncomputable section
namespace LeanFormalizations.ConnectedChartAttachmentTests
set_option backward.isDefEq.respectTransparency false

private structure Rank where
  upper : Bool
  tag : Bool
  deriving DecidableEq

private instance : PartialOrder Rank where
  le a b := a = b ∨ (a.upper = false ∧ b.upper = true)
  le_refl _ := Or.inl rfl
  le_trans _ _ _ h k := by
    rcases h with rfl | h; · exact k
    rcases k with rfl | k; · exact Or.inr h
    exact (Bool.false_ne_true (k.1.symm.trans h.2)).elim
  le_antisymm _ _ h k := by
    rcases h with h | h; · exact h
    rcases k with k | k; · exact k.symm
    exact (Bool.false_ne_true (h.1.symm.trans k.2)).elim

private abbrev low (b : Bool) : Rank := ⟨false,b⟩
private abbrev high (b : Bool) : Rank := ⟨true,b⟩
private def lower : Rank ⥤ Type where
  obj a := {x : Rank // x ≤ a}
  map h := ↾fun x ↦ ⟨x.val,x.property.trans (leOfHom h)⟩
private def lowerCone : Cocone lower where
  pt := Rank
  ι := { app := fun _ ↦ ↾Subtype.val, naturality := fun _ _ _ ↦ rfl }
private def lowerColimit : IsColimit lowerCone where
  desc s := ↾fun x ↦ s.ι.app x ⟨x,le_rfl⟩
  fac s a := by
    apply ConcreteCategory.hom_ext; intro x
    exact (ConcreteCategory.congr_hom (s.w (homOfLE x.property)) (⟨x.val,le_rfl⟩ : lower.obj x.val)).symm
  uniq s m hm := by
    apply ConcreteCategory.hom_ext; intro x; exact ConcreteCategory.congr_hom (hm x) (⟨x,le_rfl⟩ : lower.obj x)

private abbrev j : (Bool : Type) ⟶ Option Bool := ↾Option.some
private def system {W : Type} (ψ : W → (Bool ⟶ Rank)) : Marks lowerCone ψ where
  visible a i := ∀ b, ψ i b ≤ a
  upwards h v b := (v b).trans h
  atChart _ i := ↾fun b ↦ ⟨ψ i.val b,i.property b⟩
  transition _ _ := rfl
  original _ _ := rfl

private abbrev cross : Unit → (Bool ⟶ Rank) := fun _ ↦ ↾low
private abbrev m := system cross
private theorem upper_of_occurs (a : Rank) (i : m.Index a) : a.upper = true := by
  rcases i.property false with h | h; swap; exact h.2
  rcases i.property true with k | k; · exact (Bool.false_ne_true (congrArg Rank.tag (h.trans k.symm))).elim
  exact k.2
private theorem stays {a b : Rank} (h : a ⟶ b) (i : m.Index a) : a = b := by
  rcases leOfHom h with e | e; · exact e
  exact (Bool.false_ne_true (e.1.symm.trans (upper_of_occurs a i))).elim
private def tipIndex (b : Bool) : m.Index (high b) := ⟨(),fun _ ↦ Or.inr ⟨rfl,rfl⟩⟩

private def color (b : Bool) : (Option Bool : Type) ⟶ Bool := ↾fun x ↦ x.elim b (fun _ ↦ false)
private abbrev oldColor (a : Rank) : lower.obj a ⟶ Bool := ↾fun _ ↦ false
private def see (a : Rank) : stage m j a ⟶ Bool :=
  BatchInversion.desc j (marksAt m a) (oldColor a) (fun _ ↦ color a.tag) (by
    intro i; simp only [BatchInversion.mark, marksAt, Sigma.ι_comp_desc]; rfl)
private theorem see_old (a : Rank) : old m j a ≫ see a = oldColor a := BatchInversion.unit_desc ..
private theorem see_slot (a : Rank) (i : m.Index a) : slot m j a i ≫ see a = color a.tag := BatchInversion.leg_desc ..
private def incompatible : Cocone (diagram m j) where
  pt := Bool
  ι := { app := see, naturality := fun a b h ↦ by
           change stageMap m j h ≫ see b = see a ≫ 𝟙 _
           rw [Category.comp_id]; apply BatchInversion.hom_ext j (marksAt m a)
           · rw [← Category.assoc, old_map, Category.assoc, see_old, see_old]; rfl
           · intro i; rw [← Category.assoc, slot_map, see_slot, see_slot, stays h i] }

-- The mark is present in *both* high charts. A global map would have to
-- give the single interval's fresh point two different values.
example : Nonempty (m.Support ()) ∧ ¬ Nonempty (IsColimit (cocone m j)) := by
  refine ⟨⟨⟨high false,(tipIndex false).property⟩⟩, ?_⟩
  rintro ⟨hc⟩
  let d := hc.desc incompatible
  have atTip (b : Bool) : slotTotal (c := lowerCone) (ψ := cross) j () ≫ d = color b := by
    have e : compare m j (high b) ≫ d = see (high b) := hc.fac incompatible _
    rw [← show slot m j (high b) (tipIndex b) ≫ compare m j (high b) = _ from slot_compare ..,
      Category.assoc, e, see_slot]
  exact Bool.false_ne_true (congrArg (fun f : (Option Bool : Type) ⟶ Bool ↦ f none) ((atTip false).symm.trans (atTip true)))

private abbrev repeatMark : Bool → (Bool ⟶ Rank) := fun _ ↦ ↾fun _ ↦ low false
private abbrev n := system repeatMark
private local instance (i : Bool) : IsConnected (n.Support i) :=
  connected_of_birth n i (low false) fun _ ↦ ⟨fun h ↦ h false, fun h _ ↦ h⟩

-- Repeated copies of one mark are not one slot. The colimit detects their
-- different fresh values, even though the two lower maxima are incomparable.
example : ∃ k : (cocone n j).pt ⟶ Bool,
    (slotTotal (c := lowerCone) (ψ := repeatMark) j false ≫ k) none = false ∧ (slotTotal (c := lowerCone) (ψ := repeatMark) j true ≫ k) none = true := by
  let g := BatchInversion.desc j (Sigma.desc repeatMark) (↾fun _ ↦ false : Rank ⟶ Bool) color (by
    intro i; simp only [BatchInversion.mark, Sigma.ι_comp_desc]; rfl)
  let s := (cocone n j).extend g
  let h := isColimit n j lowerColimit
  have eq : g = h.desc s := h.uniq s g (fun _ ↦ rfl)
  refine ⟨h.desc s, ?_⟩; rw [← eq]
  change (BatchInversion.leg j (Sigma.desc repeatMark) false ≫ g) none = false ∧ (BatchInversion.leg j (Sigma.desc repeatMark) true ≫ g) none = true
  simp only [g, BatchInversion.leg_desc]; exact ⟨rfl,rfl⟩

section Enriched

open EnrichedLowerCharts EnrichedCategory
attribute [local instance] strictCategory
private abbrev X := Rank × SingleObj ℕ
private local instance : EnrichedCategory (Type 0) X := enrichedCategoryTypeOfCategory X
private local instance : EnrichedCategory (Type 0) (SingleObj ℕ) := enrichedCategoryTypeOfCategory _
private abbrev C := EnrichedCat.of (Type 0) X
private abbrev T := EnrichedCat.of (Type 0) (SingleObj ℕ)
private abbrev r : C → Rank := Prod.fst
private def initialOff (x y : C) (h : ¬r x ≤ r y) : IsInitial (x ⟶[Type 0] y) := by
  let no (f : x ⟶[Type 0] y) : False := h (leOfHom f.1)
  let out (Z : Type) : (x ⟶[Type 0] y) ⟶ Z := ↾fun f ↦ (no f).elim
  exact IsInitial.ofUniqueHom out (fun _ _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦ (no f).elim)

private def onChart (a : Rank) : chart r a ⟶ T where
  obj _ := SingleObj.star ℕ
  map _ _ := ↾fun f ↦ (show ℕ from f.2) * f.2
  map_id _ := by apply ConcreteCategory.hom_ext; rintro ⟨⟩; rfl
  map_comp _ _ _ := by
    apply ConcreteCategory.hom_ext; rintro ⟨f,g⟩
    let m : ℕ := f.2
    let n : ℕ := g.2
    change (n * m) * (n * m) = (n * n) * (m * m)
    ac_rfl
private def scalarCone : Cocone (EnrichedLowerCharts.diagram r) where
  pt := T
  ι := { app := onChart, naturality := fun _ _ _ ↦ EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ by
           apply ConcreteCategory.hom_ext; intro f; rfl) }

-- Descent over the fork reads a non-endomorphism in its target's chart and
-- preserves its composite with a source endomorphism. There is no top rank.
example : let x : C := (low false,SingleObj.star ℕ)
    let y : C := (high true,SingleObj.star ℕ)
    let p : x ⟶[Type 0] y := (homOfLE (Or.inr ⟨rfl,rfl⟩ : low false ≤ high true),(3 : ℕ))
    let e : x ⟶[Type 0] x := (𝟙 (low false),(2 : ℕ))
    let d := (EnrichedLowerCharts.isColimit r initialOff).desc scalarCone
    d.map x y p = (9 : ℕ) ∧ d.map x y ((eComp (Type 0) x x y) (e,p)) = (36 : ℕ) := by
  intro x y p e d
  let H := EnrichedLowerCharts.isColimit r initialOff
  have w := H.fac scalarCone (high true)
  let X' : chart r (high true) := ⟨x,Or.inr ⟨rfl,rfl⟩⟩
  let Y' : chart r (high true) := ⟨y,le_rfl⟩
  have act (b : x ⟶[Type 0] y) : d.map x y b = (show ℕ from b.2) * b.2 :=
    congrArg (fun f : chart r (high true) ⟶ T ↦ f.map X' Y' b) w
  exact ⟨act p, act _⟩

end Enriched
section SimplicialCase
open MonoidalCategory Opposite Quasicategories SimplicialLowerChartLocalization
open RightMappingComparison WalkingInversion SimplicialCategoryGenerators RankedLocalizationColimit
open scoped Simplicial
attribute [local instance] EnrichedLowerCharts.strictCategory

private def edgeRank : ArrowShape.{0} → Rank
  | .source => low false
  | .target => high true
private def twoMarks : Bool → (ArrowShape.{0} ⟶ ArrowShape.{0})
  | false => invert ≫ contract ≫ atObject (C := ArrowShape) .source
  | true => 𝟙 _

-- At the source rank only the stationary mark factors through the chart. At
-- the target rank the moving mark also factors, through the original walking functor.
example : (∃ g, g ≫ EnrichedLowerCharts.inc edgeRank (low false) = twoMarks false) ∧
    (¬ ∃ g, g ≫ EnrichedLowerCharts.inc edgeRank (low false) = twoMarks true) ∧
    (∃ g, g ≫ EnrichedLowerCharts.inc edgeRank (high true) = twoMarks true) := by
  simp only [← visible_iff]
  refine ⟨fun _ ↦ le_rfl, fun h ↦ ?_, ?_⟩
  · have bad : high true ≤ low false := h .target
    rcases bad with e | e; · cases e
    cases e.1
  · rintro (⟨⟩ | ⟨⟩); exacts [Or.inr ⟨rfl,rfl⟩,le_rfl]

-- A nonempty simplicial set cannot accidentally satisfy the weak off-order test.
example : ¬ Nonempty (toKanHomotopyCategory.obj (𝟙_ SSet.{0}) ⟶ toKanHomotopyCategory.obj void) := by
  intro h
  exact (((initial_of_hom_to_void h).to void).app (op ⦋0⦌) PUnit.unit).elim
end SimplicialCase
end LeanFormalizations.ConnectedChartAttachmentTests
end
