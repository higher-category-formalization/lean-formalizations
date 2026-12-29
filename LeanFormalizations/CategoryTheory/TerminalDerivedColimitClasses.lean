module

public import LeanFormalizations.CategoryTheory.TerminalDerivedColimit
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.Skeletal

/-!
# An invariant of the localization of set-enriched categories

For the trivial model structure on sets (HTT Example A.3.2.19), a local weak equivalence
is a bijection on each Hom. Together with essential surjectivity this is exactly an
equivalence of ordinary categories. Isomorphism classes of objects descend through
*any* localization at these equivalences. They distinguish the walking arrow from the
walking isomorphism even after localization.
-/

@[expose] public section
universe u v
open CategoryTheory Limits

namespace LeanFormalizations.TerminalDerivedColimit
namespace SetEnriched

/-- The weak equivalences for ordinary categories viewed as set-enriched categories. -/
def equivalences : MorphismProperty Cat.{v,u} := fun _ _ f ↦ f.toFunctor.IsEquivalence

section Enrichment
attribute [local instance] enrichedCategoryTypeOfCategory

/-- Original action on set-valued Homs. -/
def onSets {A B : Cat.{v,u}} (f : A ⟶ B) : EnrichedFunctor (Type v) A B :=
  enrichedFunctorTypeEquivFunctor.symm f.toFunctor

/-- The test uses the actual set-enriched Hom map, not an isomorphism of object types. -/
theorem equivalences_iff {A B : Cat.{v,u}} (f : A ⟶ B) : equivalences f ↔
    (∀ x y : A, IsIso ((onSets f).map x y)) ∧ ∀ y : B, ∃ x : A, Nonempty (f.toFunctor.obj x ≅ y) := by
  constructor
  · intro h
    let _ : f.toFunctor.IsEquivalence := h
    exact ⟨fun x y ↦ (isIso_iff_bijective _).2
      ((Functor.FullyFaithful.ofFullyFaithful f.toFunctor).map_bijective x y),
      fun y ↦ Functor.EssSurj.mem_essImage f.toFunctor y⟩
  · rintro ⟨h, es⟩
    have bij (x y : A) : Function.Bijective (f.toFunctor.map : (x ⟶ y) → _) :=
      (isIso_iff_bijective _).1 (h x y)
    let _ : f.toFunctor.Faithful := ⟨fun {x y} ↦ (bij x y).injective⟩
    let _ : f.toFunctor.Full := ⟨fun {x y} ↦ (bij x y).surjective⟩
    let _ : f.toFunctor.EssSurj := ⟨es⟩
    exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- Evaluate a unit-shaped enriched element at the unique point of the tensor unit.
With the trivial set model the base localization is the identity, so this is the
underlying ordinary category of the source's `hC`. -/
def elements (A : Cat.{v,u}) : ForgetEnrichment (Type v) A ⥤ A where
  obj x := ForgetEnrichment.to (Type v) x
  map f := ForgetEnrichment.homTo (Type v) f PUnit.unit
  map_id x := congrArg (fun k ↦ k PUnit.unit) (ForgetEnrichment.homTo_id (Type v) x)
  map_comp f g := congrArg (fun k ↦ k PUnit.unit) (ForgetEnrichment.homTo_comp (Type v) f g)

instance (A : Cat.{v,u}) : (elements A).Faithful where
  map_injective {x y} {f g} h := by
    rw [← ForgetEnrichment.homOf_homTo (Type v) f, ← ForgetEnrichment.homOf_homTo (Type v) g]
    congr 1
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩; exact h

instance (A : Cat.{v,u}) : (elements A).Full where
  map_surjective f := ⟨ForgetEnrichment.homOf (C := A) (Type v) (↾fun _ ↦ f), rfl⟩

instance (A : Cat.{v,u}) : (elements A).EssSurj where
  mem_essImage y := ⟨ForgetEnrichment.of (Type v) y, ⟨Iso.refl y⟩⟩

instance (A : Cat.{v,u}) : (elements A).IsEquivalence where

/-- Both clauses of HTT A.3.2.1, using the induced functor on unit-shaped elements for the
second clause. Thus the weak equivalences used in the localization are the source ones. -/
theorem equivalences_iff_underlying {A B : Cat.{v,u}} (f : A ⟶ B) : equivalences f ↔
    (∀ x y : A, IsIso ((onSets f).map x y)) ∧ (onSets f).forget.EssSurj := by
  rw [equivalences_iff]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun y ↦ ?_⟩, fun h y ↦ ?_⟩
  · obtain ⟨x, ⟨e⟩⟩ := h ((elements B).obj y)
    exact ⟨ForgetEnrichment.of (Type v) x, ⟨(elements B).preimageIso e⟩⟩
  · obtain ⟨x, ⟨e⟩⟩ := h.mem_essImage (ForgetEnrichment.of (Type v) y)
    exact ⟨(elements A).obj x, ⟨(elements B).mapIso e⟩⟩

end Enrichment

/-- The set of isomorphism classes, with its functorial action on ordinary functors. -/
noncomputable def classes : Cat.{v,u} ⥤ Type u where
  obj A := Skeleton A
  map f := ↾f.toFunctor.mapSkeleton.obj
  map_id A := by
    apply ConcreteCategory.hom_ext; intro x
    induction x using Quotient.inductionOn with
    | _ x => exact Functor.mapSkeleton_obj_toSkeleton _ x
  map_comp {A B C} f g := by
    apply ConcreteCategory.hom_ext; intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      change (f ≫ g).toFunctor.mapSkeleton.obj (toSkeleton x) =
        g.toFunctor.mapSkeleton.obj (f.toFunctor.mapSkeleton.obj (toSkeleton x))
      simp only [Functor.mapSkeleton_obj_toSkeleton]; rfl

theorem classes_inverts : equivalences.{v,u}.IsInvertedBy classes := by
  intro A B f hf
  let _ : f.toFunctor.IsEquivalence := hf
  exact (isIso_iff_bijective _).2 ⟨f.toFunctor.mapSkeleton_injective, f.toFunctor.mapSkeleton_surjective⟩

/-- Any isomorphism after localization induces a bijection of the original object classes. -/
noncomputable def classesIso {H : Type*} [Category* H] (Q : Cat.{v,u} ⥤ H)
    [Q.IsLocalization equivalences] {A B : Cat.{v,u}} (e : Q.obj A ≅ Q.obj B) :
    classes.obj A ≅ classes.obj B :=
  ((Localization.fac classes classes_inverts Q).app A).symm ≪≫
    (Localization.lift classes classes_inverts Q).mapIso e ≪≫ (Localization.fac classes classes_inverts Q).app B

/-- Set-enriched `[1]`: no arrow from `true` back to `false`. -/
abbrev arrow := Cat.of Bool

/-- The walking isomorphism has the same labels and one map in each ordered pair. -/
abbrev interval := Cat.of (Codiscrete Bool)

/-- The canonical inversion: it is the identity on the two labels. -/
def invert : arrow ⟶ interval := (Codiscrete.functor (id : Bool → Bool)).toCatHom

private theorem interval_classes (x y : classes.obj interval) : x = y := by
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y => exact toSkeleton_eq_toSkeleton_iff.2 ⟨Codiscrete.iso x y⟩

/-- There is no isomorphism of the two objects even in the category localized at equivalences. -/
theorem not_iso {H : Type*} [Category* H] (Q : Cat.{0,0} ⥤ H) [Q.IsLocalization equivalences] :
    ¬ Nonempty (Q.obj arrow ≅ Q.obj interval) := by
  rintro ⟨e⟩
  let h := (classesIso Q e).toEquiv
  have eq := h.injective (interval_classes (h (toSkeleton false)) (h (toSkeleton true)))
  obtain ⟨bad⟩ := toSkeleton_eq_toSkeleton_iff.1 eq
  exact (by decide : ¬ true ≤ false) (leOfHom bad.inv)

end SetEnriched
end LeanFormalizations.TerminalDerivedColimit
