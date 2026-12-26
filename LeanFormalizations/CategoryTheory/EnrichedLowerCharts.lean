module

public import Mathlib.CategoryTheory.Enriched.EnrichedCat
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Unmarked colimit of the principal lower enriched charts

For [HTT A.3.5.7–8, p. 894](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=912),
suppose the off-order mapping objects are actually initial. A compatible family of
enriched functors on the full principal lower subcategories glues strictly. A
non-initial composable pair is read in the chart at its last object's rank;
otherwise the tensor on which composition is tested is initial. No directedness
of the rank poset is used.
-/

public section
open CategoryTheory Limits EnrichedCategory MonoidalCategory
universe v u k w

namespace LeanFormalizations.EnrichedLowerCharts
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-- The ordinary category with enriched functors as its strict arrows.
Only activated locally; the operations agree with the underlying bicategory. -/
@[expose, instance_reducible] def strictCategory : Category (EnrichedCat.{v,u,k} V) where
  toCategoryStruct := EnrichedCat.bicategory.toCategoryStruct
  id_comp F := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦
    (Category.comp_id (𝟙 _ ≫ F.map x y)).trans (Category.id_comp _))
  comp_id F := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦
    (Category.comp_id (F.map x y ≫ 𝟙 _)).trans (Category.comp_id _))
  assoc F G H := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦
    (Category.comp_id ((F.map x y ≫ G.map _ _) ≫ H.map _ _)).trans (Category.assoc ..))

attribute [local instance] strictCategory
variable {R : Type w} [PartialOrder R] {C : EnrichedCat.{v,u,k} V} (r : C → R)

/-- A full lower chart: only the objects, not the Homs between them, are restricted. -/
@[expose] def chart (a : R) : EnrichedCat.{v,u,k} V := @EnrichedCat.of V _ _ {x : C // r x ≤ a}
  { Hom := fun x y ↦ x.val ⟶[V] y.val
    id := fun x ↦ eId V x.val
    comp := fun x y z ↦ eComp V x.val y.val z.val
    id_comp := fun x y ↦ e_id_comp V x.val y.val
    comp_id := fun x y ↦ e_comp_id V x.val y.val
    assoc := fun w x y z ↦ e_assoc V w.val x.val y.val z.val }

@[expose] def inc (a : R) : chart r a ⟶ C where
  obj x := x.val
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by simp; rfl

/-- Inclusion of lower charts for a comparison in the rank poset. -/
@[expose] def change {a b : R} (h : a ≤ b) : chart r a ⟶ chart r b where
  obj x := ⟨x.val,x.property.trans h⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by simp; rfl

@[expose] def diagram : R ⥤ EnrichedCat.{v,u,k} V where
  obj := chart r
  map f := change r (leOfHom f)
  map_id _ := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ Category.comp_id _)
  map_comp _ _ := EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ rfl)

@[expose] def cocone : Cocone (diagram r) where
  pt := C
  ι := { app := inc r
         naturality := fun _ _ _ ↦ EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ Category.comp_id _) }

private theorem sameMap {A B : EnrichedCat.{v,u,k} V} {F G : A ⟶ B} (h : F = G) (x y : A) :
    F.map x y ≫ eqToHom (by rw [h]) = G.map x y := by subst G; exact Category.comp_id _

section Descent
variable (s : Cocone (diagram r))
private abbrev own (x : C) : chart r (r x) := (⟨x,le_rfl⟩ : {z : C // r z ≤ r x})
private abbrev value (x : C) := (s.ι.app (r x)).obj (own r x)

private theorem label (a : R) (x : chart r a) : (s.ι.app a).obj x = value r s x.val :=
  congrArg (fun F : chart r (r x.val) ⟶ s.pt ↦ F.obj (own r x.val)) (s.w (homOfLE x.property))

/-- Change object names by equalities but keep the original transported Hom maps. -/
private def relabel {A B : EnrichedCat.{v,u,k} V} (F : A ⟶ B) (o : A → B) (ho : F.obj = o) : A ⟶ B where
  obj := o
  map x y := F.map x y ≫ eqToHom (by rw [ho])
  map_id x := by subst o; simpa only [eqToHom_refl, Category.comp_id] using F.map_id x
  map_comp x y z := by subst o; simpa only [eqToHom_refl, Category.comp_id] using F.map_comp x y z

private theorem relabel_eq {A B : EnrichedCat.{v,u,k} V} (F : A ⟶ B) (o : A → B) (ho : F.obj = o) :
    relabel F o ho = F := by
  subst o; apply EnrichedFunctor.ext V (F := relabel F F.obj rfl) (G := F) (fun _ ↦ rfl); intro x y; simp [relabel]

private abbrev norm (a : R) : chart r a ⟶ s.pt :=
  relabel (s.ι.app a) (fun x ↦ value r s x.val) (funext (label r s a))
private theorem norm_eq (a : R) : norm r s a = s.ι.app a := relabel_eq ..

private theorem norm_change {a b : R} (h : a ≤ b) : change r h ≫ norm r s b = norm r s a := by
  rw [norm_eq, norm_eq]; exact s.w (homOfLE h)

private theorem agree {a b : R} (h : a ≤ b) (x y : chart r a) :
    (norm r s b).map ((change r h).obj x) ((change r h).obj y) = (norm r s a).map x y := by
  have e := sameMap (norm_change r s h) x y
  change (𝟙 _ ≫ _) ≫ 𝟙 _ = _ at e
  simpa only [Category.id_comp, Category.comp_id] using e

variable (off : ∀ x y : C, ¬ r x ≤ r y → IsInitial (x ⟶[V] y))

private def patch (x y : C) : (x ⟶[V] y) ⟶ (value r s x ⟶[V] value r s y) := by
  classical
  exact if h : r x ≤ r y then (norm r s (r y)).map ⟨x,h⟩ (own r y) else (off x y h).to _

private theorem patch_at (a : R) (x y : chart r a) : patch r s off x.val y.val = (norm r s a).map x y := by
  classical
  by_cases h : r x.val ≤ r y.val
  · rw [patch, dite_eq_left h]
    exact (agree r s y.property (⟨x.val,h⟩ : chart r (r y.val)) (own r y.val)).symm
  · exact (off _ _ h).hom_ext _ _

variable [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]

private def glue : C ⟶ s.pt where
  obj := value r s
  map := patch r s off
  map_id x := by
    rw [patch_at r s off (r x) (own r x) (own r x)]; exact (norm r s (r x)).map_id (own r x)
  map_comp x y z := by
    by_cases xy : r x ≤ r y
    · by_cases yz : r y ≤ r z
      · let a : chart r (r z) := ⟨x,xy.trans yz⟩
        let b : chart r (r z) := ⟨y,yz⟩
        let c := own r z
        rw [patch_at r s off _ a c, patch_at r s off _ a b, patch_at r s off _ b c]
        exact (norm r s _).map_comp a b c
      · exact ((off _ _ yz).isInitialObj (tensorLeft (x ⟶[V] y))).hom_ext _ _
    · exact ((off _ _ xy).isInitialObj (tensorRight (y ⟶[V] z))).hom_ext _ _

private theorem fac (a : R) : inc r a ≫ glue r s off = s.ι.app a := by
  rw [← norm_eq r s a]; refine EnrichedFunctor.ext V (fun _ ↦ rfl) (fun x y ↦ ?_)
  exact ((Category.comp_id _).trans (Category.id_comp _)).trans (patch_at r s off a x y)

/-- Under the strict initial-Hom hypothesis the unmarked lower inclusions
already exhibit the given enriched category as their colimit. -/
def isColimit : IsColimit (cocone r) where
  desc s := glue r s off
  fac s := fac r s off
  uniq s f hf := by
    have e (a : R) : inc r a ≫ f = inc r a ≫ glue r s off := (hf a).trans (fac r s off a).symm
    have eo (x : C) := congrArg (fun F : chart r (r x) ⟶ s.pt ↦ F.obj (own r x)) (e (r x))
    refine EnrichedFunctor.ext V eo (fun x y ↦ ?_)
    by_cases h : r x ≤ r y
    · have k := sameMap (e (r y)) (⟨x,h⟩ : chart r (r y)) (own r y)
      change (𝟙 _ ≫ f.map x y) ≫ eqToHom _ = 𝟙 _ ≫ (glue r s off).map x y at k
      simpa only [Category.id_comp] using k
    · exact (off x y h).hom_ext _ _

end Descent
end
end LeanFormalizations.EnrichedLowerCharts
