module

public import LeanFormalizations.CategoryTheory.CatDiagramObjectLifting
public import LeanFormalizations.Quasicategories.SimplicialLocalFibration
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Enriched.EnrichedCat
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
public import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# No change of category is needed in HTT A.3.5.9 for set enrichment

An object first occurs at its own rank. Lift it there and apply the structure maps to
obtain compatible objects in all higher charts. Full faithfulness of a set-enriched
trivial fibration then supplies a unique action on arrows. Thus the actual diagram of
full lower subcategories is already projectively cofibrant for an arbitrary poset. In
a different enrichment a locally trivial fibration need not be an isomorphism on Homs.
-/

@[expose] public section
open CategoryTheory Limits
universe v u r
namespace LeanFormalizations.CatDiagramObjectLifting
/-- Compare the right class with equivalence plus the original strict isomorphism-lifting
predicate (Cisinski 3.3.9–10; Riehl–Verity 1.2.11, trivial-fibration clause only). -/
theorem trivial_iff {X Y : Cat.{v,u}} (p : X ⟶ Y) :
    trivial p ↔ p.toFunctor.IsEquivalence ∧
      Quasicategories.SimplicialLocalFibration.LiftsIsomorphisms p.toFunctor := by
  constructor
  · rintro ⟨sur, bij⟩
    let _ : p.toFunctor.Faithful := ⟨fun {x y} ↦ (bij x y).injective⟩
    let _ : p.toFunctor.Full := ⟨fun {x y} ↦ (bij x y).surjective⟩
    let _ : p.toFunctor.EssSurj := ⟨fun y ↦ by obtain ⟨x,h⟩ := sur y; exact ⟨x,⟨eqToIso h⟩⟩⟩
    refine ⟨⟨inferInstance, inferInstance, inferInstance⟩, fun x y e ↦ ?_⟩
    obtain ⟨x',rfl⟩ := sur y
    exact ⟨x',p.toFunctor.preimageIso e, IsHomLift.of_fac _ _ _ rfl rfl (by simp)⟩
  · rintro ⟨he, h⟩
    refine ⟨fun y ↦ ?_, (Functor.FullyFaithful.ofFullyFaithful p.toFunctor).map_bijective⟩
    obtain ⟨x,⟨e⟩⟩ := Functor.EssSurj.mem_essImage p.toFunctor y
    obtain ⟨x',i,hi⟩ := h x y e
    exact ⟨x', IsHomLift.codomain_eq p.toFunctor e.hom i.hom⟩

/-- In the A.2.8.1 projective test the right maps are simultaneously objectwise
isofibrations and objectwise equivalences. This formulation uses the existing
strict isomorphism-lifting predicate, not essential surjectivity in its place. -/
theorem projective_iff_folk {J : Type r} [Category* J] {A B : J ⥤ Cat.{v,u}} (i : A ⟶ B)
    (fib weak : MorphismProperty Cat.{v,u})
    (hf : ∀ {X Y : Cat.{v,u}} (p : X ⟶ Y), fib p ↔
      Quasicategories.SimplicialLocalFibration.LiftsIsomorphisms p.toFunctor)
    (hw : ∀ {X Y : Cat.{v,u}} (p : X ⟶ Y), weak p ↔ p.toFunctor.IsEquivalence) :
    (fib.functorCategory J ⊓ weak.functorCategory J).llp i ↔
      ((MorphismProperty.epimorphisms (Type u)).functorCategory J).llp (objects i) := by
  have eq : fib.functorCategory J ⊓ weak.functorCategory J = trivial.functorCategory J := by
    funext X Y p; apply propext
    exact ⟨fun ⟨a,b⟩ j ↦ (trivial_iff _).2 ⟨(hw _).1 (b j),(hf _).1 (a j)⟩, fun h ↦
      ⟨fun j ↦ (hf _).2 ((trivial_iff _).1 (h j)).2, fun j ↦ (hw _).2 ((trivial_iff _).1 (h j)).1⟩⟩
  rw [eq, projective_iff]
namespace Ranked
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {R : Type r} [Preorder R] {C : Cat.{v,u}} (rank : C → R)

abbrev within (a : R) : ObjectProperty C := fun z ↦ rank z ≤ a

/-- The actual full subcategories on the rank predicate, with their original inclusions. -/
def lower : R ⥤ Cat.{v,u} where
  obj a := Cat.of (within rank a).FullSubcategory
  map {a b} f := (ObjectProperty.ιOfLE (P := within rank a) (P' := within rank b)
    (fun _ h ↦ h.trans (leOfHom f))).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Every original arrow between chart objects is retained, not just the identities. -/
theorem transition_arrow {a b : R} (f : a ⟶ b) {x y : (within rank a).FullSubcategory} (g : x ⟶ y) :
    (((lower rank).map f).toFunctor.map g).hom = g.hom := rfl

/-- An old object viewed at the rank where it first occurs. -/
def first (z : C) : (within rank (rank z)).FullSubcategory := ⟨z,le_rfl⟩

section Labels
variable {U V : R ⥤ Type u} (p : U ⟶ V) (b : lower rank ⋙ Cat.objects ⟶ V)
    (choice : ∀ z : C, U.obj (rank z))

/-- Propagate a prescribed choice for each old object, starting at its rank. -/
def propagate : lower rank ⋙ Cat.objects ⟶ U where
  app _ := ↾fun x ↦ U.map (homOfLE x.property) (choice x.obj)
  naturality a a' f := by
    apply ConcreteCategory.hom_ext; intro x
    exact ConcreteCategory.congr_hom (U.map_comp (homOfLE x.property) f) (choice x.obj)

/-- At its birth rank the lift is the prescribed value, even for nonconstant test diagrams. -/
theorem propagate_first (z : C) : (propagate rank choice).app _ (first rank z) = choice z :=
  ConcreteCategory.congr_hom (U.map_id (rank z)) _

theorem propagate_right (h : ∀ z : C, p.app _ (choice z) = b.app _ (first rank z)) :
    propagate rank choice ≫ p = b := by
  apply NatTrans.ext; funext a; apply ConcreteCategory.hom_ext; intro x
  let f := homOfLE x.property
  have e := ConcreteCategory.congr_hom (p.naturality f) (choice x.obj)
  change p.app a (U.map f (choice x.obj)) = _
  exact e.trans ((congrArg (V.map f ·) (h x.obj)).trans
    (ConcreteCategory.congr_hom (b.naturality f) (first rank x.obj)).symm)

end Labels

/-- The original chart diagram lifts out of any initial diagram against the pointwise
set-enriched trivial fibrations. Nothing about an ambient diagram model is assumed. -/
theorem projective {S : R ⥤ Cat.{v,u}} (empty : IsInitial S) :
    (trivial.functorCategory R).llp (empty.to (lower rank)) := by
  intro U V q hq
  constructor; intro a b sq
  have pick (z : C) := (hq (rank z)).1 ((b.app _).toFunctor.obj (first rank z))
  choose k hk using pick
  let o := propagate rank (U := U ⋙ Cat.objects) k
  have hr : o ≫ objects q = objects b := propagate_right rank (objects q) (objects b) k hk
  let _ : ∀ j, (q.app j).toFunctor.Full := fun j ↦ ⟨fun {x y} ↦ ((hq j).2 x y).surjective⟩
  let _ : ∀ j, (q.app j).toFunctor.Faithful := fun j ↦ ⟨fun {x y} ↦ ((hq j).2 x y).injective⟩
  exact CommSq.HasLift.mk' ⟨diagonal o hr, empty.hom_ext _ _, diagonal_right o hr⟩

end
end Ranked

namespace SetCase

/-- A concrete empty category at the same object and Hom universe levels as the target. -/
abbrev emptyCat := testCat.{v,u} PEmpty.{u+1}

def emptyInitial : IsInitial emptyCat.{v,u} := IsInitial.ofUniqueHom
  (fun A ↦ (show emptyCat ⥤ A from {
    obj z := (label z).elim
    map {z} := (label z).elim
    map_id z := (label z).elim
    map_comp {z} := (label z).elim }).toCatHom)
  (fun _ _ ↦ Cat.Hom.ext (CategoryTheory.Functor.ext (fun z ↦ (label z).elim) (fun z ↦ (label z).elim)))

/-- Decode the original set enrichment using Mathlib's equivalence, with its original
object type and Hom sets. -/
abbrev ordinary (C : EnrichedCat.{v,v+1,u} (Type v)) : Cat.{v,u} :=
  @Cat.of C (categoryOfEnrichedCategoryType C)

/-- Decode an enriched functor without changing its maps on objects or on Homs. -/
abbrev ordinaryMap {C D : EnrichedCat.{v,v+1,u} (Type v)} (f : EnrichedFunctor (Type v) C D) :
    ordinary C ⟶ ordinary D :=
  (show ordinary C ⥤ ordinary D from
    enrichedFunctorTypeEquivFunctor (C := (C : Type u)) (D := (D : Type u)) f).toCatHom

variable {R : Type r} [PartialOrder R] (C : EnrichedCat.{v,v+1,u} (Type v)) (rank : C → R)

/-- In the trivial set model the off-order hypothesis can equivalently be read on
every arrow of the original enrichment. -/
theorem offOrder_iff : (∀ x y : C, ¬ rank x ≤ rank y → Nonempty (IsInitial (x ⟶[Type v] y))) ↔
    ∀ (x y : C), (x ⟶[Type v] y) → rank x ≤ rank y := by
  refine ⟨fun h x y f ↦ ?_, fun h x y hn ↦ (Types.initial_iff_empty _).2 ⟨fun f ↦ hn (h x y f)⟩⟩
  by_contra hn
  exact ((Types.initial_iff_empty _).1 (h x y hn)).false f

/-- Witness data in A.3.5.9 at the trivial model on sets. The local comparison is an
isomorphism (a trivial fibration in this base). The initial diagram and its unique map
are constructed, not inputs. -/
structure Replacement where
  source : EnrichedCat.{v,v+1,u} (Type v)
  comparison : EnrichedFunctor (Type v) source C
  bijective : Function.Bijective comparison.obj
  localIso (x y : source) : IsIso (comparison.map x y)
  equivalence : (ordinaryMap comparison).toFunctor.IsEquivalence
  offOrder (x y : source) : ¬ rank (comparison.obj x) ≤ rank (comparison.obj y) →
    Nonempty (IsInitial (x ⟶[Type v] y))
  projective : (trivial.functorCategory R).llp ((Functor.isInitialConst R emptyInitial).to
    (Ranked.lower (C := ordinary source) (fun z ↦ rank (comparison.obj z))))

/-- The identity is an actual replacement: keep all original objects, arrows and full
lower charts, rather than replacing a chart by an equivalent discrete diagram. -/
def identityReplacement
    (off : ∀ x y : C, ¬ rank x ≤ rank y → Nonempty (IsInitial (x ⟶[Type v] y))) : Replacement C rank where
  source := C
  comparison := EnrichedFunctor.id (Type v) C
  bijective := Function.bijective_id
  localIso _ _ := inferInstanceAs (IsIso (𝟙 _))
  equivalence := inferInstanceAs (Functor.IsEquivalence (𝟭 (ordinary C)))
  offOrder := off
  projective := Ranked.projective _ _

/-- Any originally chosen enriched classifier lifts unchanged through this comparison,
with equality of functors on its original domain. -/
theorem classifier_comparison (off) {A : Type*} [EnrichedCategory (Type v) A]
    (m : EnrichedFunctor (Type v) A C) :
    m.comp (Type v) (identityReplacement C rank off).comparison = m := by
  apply EnrichedFunctor.ext (Type v) (fun _ ↦ rfl)
  intro x y
  exact (Category.comp_id _).trans (Category.comp_id _)

end SetCase
end LeanFormalizations.CatDiagramObjectLifting
