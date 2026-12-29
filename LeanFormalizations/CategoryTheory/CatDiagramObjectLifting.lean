module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Enriched.Basic
public import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Projective lifting for diagrams of ordinary categories

In set enrichment with the trivial base model, the trivial fibrations of enriched
categories are surjective on objects and bijective on every Hom. In a square against
such maps, once a *natural* diagonal on objects is specified, there is exactly one
possible action on arrows. Conversely codiscrete targets test arbitrary object squares.
This gives the projective lifting test used for
[HTT A.3.5.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=912).
-/

@[expose] public section
open CategoryTheory
universe v u r s

namespace LeanFormalizations.CatDiagramObjectLifting
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The original trivial-fibration test: every target label has a preimage, and the maps
between the original Hom sets are bijections. -/
def trivial : MorphismProperty Cat.{v,u} := fun _ _ p ↦ Function.Surjective p.toFunctor.obj ∧
  ∀ x y, Function.Bijective (p.toFunctor.map : (x ⟶ y) → _)

attribute [local instance] enrichedCategoryTypeOfCategory in
/-- The local part is an isomorphism of the actual set-valued enriched Hom objects. -/
theorem trivial_iff_setEnriched {X Y : Cat.{v,u}} (p : X ⟶ Y) : trivial p ↔
    Function.Surjective p.toFunctor.obj ∧
    ∀ x y : X, IsIso ((enrichedFunctorTypeEquivFunctor.symm p.toFunctor).map x y) := by
  apply and_congr_right; intro _
  exact forall_congr' fun x ↦ forall_congr' fun y ↦
    (isIso_iff_bijective ((enrichedFunctorTypeEquivFunctor.symm p.toFunctor).map x y)).symm

section Component
variable {A X Y : Cat.{v,u}} (p : X ⟶ Y)

/-- Equality of functors over a faithful functor still requires equality on objects. -/
theorem ext_over [p.toFunctor.Faithful] {a b : A ⟶ X}
    (ho : ∀ z, a.toFunctor.obj z = b.toFunctor.obj z) (h : a ≫ p = b ≫ p) : a = b := by
  apply Cat.Hom.ext; refine CategoryTheory.Functor.ext ho ?_
  intro z z' g
  apply p.toFunctor.map_injective
  simp only [Functor.map_comp, eqToHom_map]
  exact Functor.congr_hom (congrArg Cat.Hom.toFunctor h) g

variable [p.toFunctor.Full] [p.toFunctor.Faithful] (b : A ⟶ Y)
    (o : A → X) (ho : ∀ a, p.toFunctor.obj (o a) = b.toFunctor.obj a)

/-- Lift a functor on its prescribed object function using full faithfulness on the right. -/
def component : A ⟶ X :=
  let b' := b.toFunctor.copyObj (fun a ↦ p.toFunctor.obj (o a)) (fun a ↦ eqToIso (ho a).symm)
  (show A ⥤ X from {
    obj := o
    map := fun g ↦ p.toFunctor.preimage (b'.map g)
    map_id := fun a ↦ p.toFunctor.map_injective <| (p.toFunctor.map_preimage _).trans
      ((b'.map_id a).trans (p.toFunctor.map_id _).symm)
    map_comp := fun f g ↦ p.toFunctor.map_injective (by
      rw [p.toFunctor.map_preimage, b'.map_comp, p.toFunctor.map_comp,
        p.toFunctor.map_preimage, p.toFunctor.map_preimage]) }).toCatHom

theorem component_right : component p b o ho ≫ p = b := by
  apply Cat.Hom.ext; refine CategoryTheory.Functor.ext ho ?_
  intro z z' g; exact p.toFunctor.map_preimage _

end Component

variable {J : Type r} [Category.{s} J] {A B X Y : J ⥤ Cat.{v,u}}

/-- The actual natural transformation on object sets. -/
abbrev objects {A B : J ⥤ Cat.{v,u}} (i : A ⟶ B) : A ⋙ Cat.objects ⟶ B ⋙ Cat.objects :=
  Functor.whiskerRight i Cat.objects

section Prescribed
variable {a : A ⟶ X} {i : A ⟶ B} {p : X ⟶ Y} {b : B ⟶ Y}
    [∀ j, (p.app j).toFunctor.Full] [∀ j, (p.app j).toFunctor.Faithful]
    (o : B ⋙ Cat.objects ⟶ X ⋙ Cat.objects) (hr : o ≫ objects p = objects b)

/-- Construct the natural diagonal from its object map and right triangle, before using
the left triangle. Naturality on arrows is proved by faithfulness, not assumed. -/
def diagonal : B ⟶ X where
  app j := component (p.app j) (b.app j) (o.app j)
    (fun z ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hr j) z)
  naturality j k f := by
    apply ext_over (p.app k)
    · intro z; exact ConcreteCategory.congr_hom (o.naturality f) z
    · rw [Category.assoc, component_right, Category.assoc, p.naturality, ← Category.assoc,
        component_right, b.naturality]

theorem diagonal_objects : objects (diagonal o hr) = o := rfl

@[reassoc] theorem diagonal_right : diagonal o hr ≫ p = b :=
  NatTrans.ext (funext fun j ↦ component_right (p.app j) (b.app j) (o.app j)
    (fun z ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hr j) z))

include hr in
@[reassoc] theorem diagonal_left (sq : CommSq a i p b) (hl : objects i ≫ o = objects a) :
    i ≫ diagonal o hr = a := by
  ext j : 2
  apply ext_over (p.app j)
  · exact fun z ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hl j) z
  · change (i.app j ≫ (diagonal o hr).app j) ≫ p.app j = _
    rw [Category.assoc, show (diagonal o hr).app j ≫ p.app j = _ from NatTrans.congr_app (diagonal_right o hr) j]
    exact (NatTrans.congr_app sq.w j).symm

/-- There is at most one natural diagonal over the specified objects and the given bottom. -/
theorem diagonal_unique (d : B ⟶ X) (hd : d ≫ p = b) (hobj : objects d = o) : d = diagonal o hr := by
  ext j : 2
  exact ext_over (p.app j) (fun z ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hobj j) z)
    ((NatTrans.congr_app hd j).trans (NatTrans.congr_app (diagonal_right o hr) j).symm)

end Prescribed

/-- Sufficiency: lift objects against the objectwise surjections and uniquely recover the functors. -/
theorem projective_of_objects (i : A ⟶ B)
    (hi : ((MorphismProperty.epimorphisms (Type u)).functorCategory J).llp (objects i)) :
    (trivial.functorCategory J).llp i := by
  intro X Y p hp
  have hs : (MorphismProperty.epimorphisms (Type u)).functorCategory J (objects p) :=
    fun j ↦ (epi_iff_surjective _).2 (hp j).1
  let _ : ∀ j, (p.app j).toFunctor.Full := fun j ↦ ⟨fun {x y} ↦ ((hp j).2 x y).surjective⟩
  let _ : ∀ j, (p.app j).toFunctor.Faithful := fun j ↦ ⟨fun {x y} ↦ ((hp j).2 x y).injective⟩
  let _ := hi _ hs
  constructor; intro a b sq
  have os : CommSq (objects a) (objects i) (objects p) (objects b) := by
    constructor; exact congrArg (fun t ↦ objects t) sq.w
  exact CommSq.HasLift.mk' ⟨diagonal os.lift os.fac_right,
    diagonal_left os.lift os.fac_right sq os.fac_left, diagonal_right os.lift os.fac_right⟩

section Converse

/-- Mathlib's codiscrete category, with its unit Hom sets lifted to the required Hom universe. -/
abbrev testCat (S : Type u) : Cat.{v,u} := Cat.of (ULiftHom.{v} (Codiscrete S))

/-- Read the original label of an object in the codiscrete test. -/
abbrev label {S : Type u} (x : testCat.{v} S) : S := (show Codiscrete S from x).as

/-- Include a label in the codiscrete test at the required Hom universe. -/
abbrev pack {S : Type u} (s : S) : testCat.{v} S := Codiscrete.mk s

/-- Equality into the test category only depends on the original labels. -/
theorem test_ext {D : Cat.{v,u}} {S : Type u} {f g : D ⟶ testCat S}
    (e : ∀ z, label (f.toFunctor.obj z) = label (g.toFunctor.obj z)) : f = g := by
  apply Cat.Hom.ext
  refine CategoryTheory.Functor.ext (fun z ↦ congrArg (pack.{v}) (e z)) ?_
  exact fun _ _ _ ↦ Subsingleton.elim (α := ULift.{v} Unit) _ _

/-- A functor into the lifted codiscrete category is determined by its labels. -/
def fromLabels {D : Cat.{v,u}} {S : Type u} (f : D → S) : D ⟶ testCat S :=
  (show D ⥤ testCat.{v} S from { obj x := pack (f x), map _ := ⟨()⟩ }).toCatHom

/-- Lift the codiscrete test functor without raising the object universe. -/
def tester : Type u ⥤ Cat.{v,u} where
  obj := testCat
  map f := fromLabels (fun x ↦ f (label x))
  map_id _ := test_ext fun _ ↦ rfl
  map_comp _ _ := test_ext fun _ ↦ rfl

private theorem tester_trivial {S T : Type u} {f : S ⟶ T} (h : Function.Surjective f) :
    trivial (tester.{v}.map f) := by
  refine ⟨fun y ↦ ?_, fun x y ↦ ⟨?_,?_⟩⟩
  · obtain ⟨x,hx⟩ := h (label y)
    exact ⟨pack x, congrArg (pack.{v}) hx⟩
  · exact fun _ _ _ ↦ Subsingleton.elim (α := ULift.{v} Unit) _ _
  · exact fun _ ↦ ⟨⟨()⟩, Subsingleton.elim (α := ULift.{v} Unit) _ _⟩

/-- The mate of an object assignment into the test diagram of codiscrete categories. -/
def intoTest {D : J ⥤ Cat.{v,u}} {S : J ⥤ Type u} (f : D ⋙ Cat.objects ⟶ S) : D ⟶ S ⋙ tester where
  app j := fromLabels (f.app j)
  naturality a b g := by
    apply test_ext; intro z
    change f.app b ((D.map g).toFunctor.obj z) = S.map g (f.app a z)
    exact ConcreteCategory.congr_hom (f.naturality g) (show (D ⋙ Cat.objects).obj a from z)

/-- Read back the original labels of a functor into that test diagram. -/
def readTest {D : J ⥤ Cat.{v,u}} {S : J ⥤ Type u} (f : D ⟶ S ⋙ tester) : D ⋙ Cat.objects ⟶ S where
  app j := ↾fun z ↦ label ((f.app j).toFunctor.obj z)
  naturality _ _ g := ConcreteCategory.hom_ext _ _ fun z ↦
    congrArg (fun k ↦ label (k.toFunctor.obj z)) (f.naturality g)

/-- Necessity: every objectwise surjection is tested by a right map of codiscrete diagrams. -/
theorem projective_objects (i : A ⟶ B) (hi : (trivial.functorCategory J).llp i) :
    ((MorphismProperty.epimorphisms (Type u)).functorCategory J).llp (objects i) := by
  intro S T p hp
  let q := Functor.whiskerRight p tester.{v}
  have hq : trivial.functorCategory J q := fun j ↦ tester_trivial ((epi_iff_surjective _).1 (hp j))
  let _ := hi q hq
  constructor; intro a b os
  have sq : CommSq (intoTest a) i q (intoTest b) := by
    constructor
    apply NatTrans.ext; funext j
    apply test_ext; intro z
    change p.app j (a.app j z) = b.app j ((i.app j).toFunctor.obj z)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app os.w j) (show (A ⋙ Cat.objects).obj j from z)
  refine CommSq.HasLift.mk' ⟨readTest sq.lift, ?_, ?_⟩
  · apply NatTrans.ext; funext j; apply ConcreteCategory.hom_ext; intro z
    exact congrArg (fun k ↦ label (k.toFunctor.obj z)) (NatTrans.congr_app sq.fac_left j)
  · apply NatTrans.ext; funext j; apply ConcreteCategory.hom_ext; intro z
    exact congrArg (fun k ↦ label (k.toFunctor.obj z)) (NatTrans.congr_app sq.fac_right j)

/-- The projective left class of ordinary category diagrams is created on object diagrams. -/
theorem projective_iff (i : A ⟶ B) : (trivial.functorCategory J).llp i ↔
    ((MorphismProperty.epimorphisms (Type u)).functorCategory J).llp (objects i) :=
  ⟨projective_objects i, projective_of_objects i⟩

end Converse

end
end LeanFormalizations.CatDiagramObjectLifting
