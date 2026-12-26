module

import LeanFormalizations.Quasicategories.EnrichedObjectInterval
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-! The set model used in the Book's `Examples/ModelCategoryHomotopyExtension.lean`
(injections, surjections, all weak equivalences) makes it possible to change vertices
strictly while testing a nonconstant projection. All instances here are local. -/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
open LeanFormalizations.RelativeInterval

namespace LeanFormalizations.RelativeIntervalTests

noncomputable section
set_option backward.isDefEq.respectTransparency false
local instance : CategoryWithCofibrations (Type 0) := ⟨monomorphisms _⟩
local instance : CategoryWithFibrations (Type 0) := ⟨epimorphisms _⟩
local instance : CategoryWithWeakEquivalences (Type 0) := ⟨⊤⟩

private theorem liftSet {A B X Y : Type} (i : A ⟶ B) (p : X ⟶ Y)
    (hi : Mono i) (hp : Epi p) : HasLiftingProperty i p := by
  classical
  let inj := (mono_iff_injective i).1 hi
  let sur := (epi_iff_surjective p).1 hp
  refine ⟨fun {f g} s ↦ ?_⟩
  let other (b : B) := Function.surjInv sur (g b)
  let k : B ⟶ X := TypeCat.ofHom (Function.extend i f other)
  have top (a : A) : k (i a) = f a := inj.extend_apply f other a
  refine CommSq.HasLift.mk' ⟨k, ConcreteCategory.hom_ext _ _ top, ?_⟩
  ext b
  change p (k b) = g b
  by_cases h : ∃ a, i a = b
  · obtain ⟨a, rfl⟩ := h
    rw [top]; exact ConcreteCategory.congr_hom s.w a
  · change p (Function.extend i f other b) = g b
    rw [Function.extend_apply' _ _ _ h]; exact Function.rightInverse_surjInv sur _

local instance : (monomorphisms (Type 0)).HasFactorization (epimorphisms _) where
  nonempty_mapFactorizationData {A B} f := ⟨{
    Z := B ⊕ A, i := TypeCat.ofHom Sum.inr, p := TypeCat.ofHom (Sum.elim id f), fac := rfl
    hi := (mono_iff_injective _).2 Sum.inr_injective
    hp := (epi_iff_surjective _).2 fun b ↦ ⟨Sum.inl b, rfl⟩ }⟩

local instance : ModelCategory (Type 0) := by
  let : (weakEquivalences (Type 0)).HasTwoOutOfThreeProperty :=
    inferInstanceAs (⊤ : MorphismProperty (Type 0)).HasTwoOutOfThreeProperty
  have h := IsWeakFactorizationSystem.mk' (monomorphisms (Type 0)) (epimorphisms _) liftSet
  let : (trivialCofibrations (Type 0)).IsWeakFactorizationSystem (fibrations _) := by
    change IsWeakFactorizationSystem (monomorphisms _ ⊓ ⊤) (epimorphisms _); simpa using h
  let : (cofibrations (Type 0)).IsWeakFactorizationSystem (trivialFibrations _) := by
    change IsWeakFactorizationSystem (monomorphisms _) (epimorphisms _ ⊓ ⊤); simpa using h
  exact ModelCategory.mk' (Type 0)

private abbrev Q (_ : Bool) : Type := Unit
private abbrev S := adjoin (Bool : Type) Q
private abbrev B := S ⊕ Unit
private abbrev k : S ⟶ B := TypeCat.ofHom Sum.inl
private abbrev p : (Bool × Bool : Type) ⟶ Bool := TypeCat.ofHom Prod.fst
private abbrev j : (Bool : Type) ⟶ Option Bool := TypeCat.ofHom some
private abbrev r : (Option Bool : Type) ⟶ Unit := TypeCat.ofHom fun _ ↦ ()
private abbrev ε (b : Bool) : (Unit : Type) ⟶ Option Bool := TypeCat.ofHom fun _ ↦ some b
private def T : Precylinder (Unit : Type) where
  I := Option Bool
  i₀ := ε false
  i₁ := ε true
  π := r
  i₀_π := rfl
  i₁_π := rfl

private instance : Cofibration k := ⟨(mono_iff_injective _).2 Sum.inl_injective⟩
private instance : Cofibration j := ⟨(mono_iff_injective _).2 (Option.some_injective Bool)⟩
private instance : Fibration p := ⟨(epi_iff_surjective _).2 fun b ↦ ⟨(b,false), rfl⟩⟩
private instance : Cofibration T.i₁ := ⟨(mono_iff_injective _).2 fun _ _ _ ↦ Subsingleton.elim ..⟩
private instance : WeakEquivalence T.i₁ := ⟨trivial⟩

private abbrev value (i t : Bool) : (Unit : Type) ⟶ Bool × Bool := TypeCat.ofHom fun _ ↦ (i,t)
private abbrev lower (i : Bool) : (Unit : Type) ⟶ Bool := TypeCat.ofHom fun _ ↦ i
private abbrev arrow (i : Bool) : (Bool : Type) ⟶ Bool × Bool := TypeCat.ofHom fun t ↦ (i,t)
private abbrev orig : (Bool : Type) ⟶ Bool × Bool := TypeCat.ofHom fun a ↦ (!a,false)
private def initial : S ⟶ Bool × Bool := coprod.desc orig (Sigma.desc fun i ↦ value i true)
private def g : B ⟶ Bool × Bool := TypeCat.ofHom (Sum.elim initial fun _ ↦ (true,false))
private abbrev d := g ≫ p

private theorem start (i : Bool) : slot (Bool : Type) Q i ≫ k ≫ g = value i true := by
  change slot (Bool : Type) Q i ≫ initial = _
  simp [slot, initial]

private def h (i : Bool) := by
  let : WeakEquivalence (pushout.inl (arrow i) j) := ⟨trivial⟩
  exact realize j r p (arrow i) (lower i) rfl

private theorem restrictSide (i b : Bool) : ε b ≫ (h i).val = value i b := by
  let atB : (Unit : Type) ⟶ Bool := TypeCat.ofHom fun _ ↦ b
  change (atB ≫ j) ≫ (h i).val = _
  rw [Category.assoc, (h i).property.1]; rfl

-- Change both new labels at distinct values of the base. A full old Bool summand
-- stays fixed, and k misses an extra point where the lower triangle still matters.
example : ∃ g' : B ⟶ Bool × Bool, g' ≠ g ∧ coprod.inl ≫ k ≫ g' = orig ∧
    (∀ i, slot (Bool : Type) Q i ≫ k ≫ g' = value i false) ∧ g' ≫ p = d ∧
    Nonempty (RelativeHomotopy (coprod.inl ≫ k) p d g g') := by
  have base (i : Bool) : lower i = slot (Bool : Type) Q i ≫ k ≫ d := by
    rw [show slot (Bool : Type) Q i ≫ k ≫ d = (slot (Bool : Type) Q i ≫ k ≫ g) ≫ p from by simp [d], start]
    rfl
  let : ∀ _ : Bool, Cofibration T.i₁ := fun _ ↦ inferInstance
  let : ∀ _ : Bool, WeakEquivalence T.i₁ := fun _ ↦ inferInstance
  obtain ⟨g', old, new, over, cyl⟩ := rectifyFamily (fun _ : Bool ↦ T) k p d g rfl (fun i ↦ (h i).val)
    (fun i ↦ (restrictSide i true).trans (start i).symm) (fun i ↦ (h i).property.2.trans (congrArg (r ≫ ·) (base i)))
  have moved i := (new i).trans (restrictSide i false)
  refine ⟨g', ?_, old.trans ?_, moved, over, cyl⟩
  · intro eq
    have bad := moved false
    rw [eq, start] at bad
    exact (by decide : true ≠ false) (congrArg (fun f : (Unit : Type) ⟶ Bool × Bool ↦ (f ()).2) bad)
  · change coprod.inl ≫ initial = _
    exact coprod.inl_desc ..


-- The map `some` misses `none`. The opposite model must exchange the two
-- classes; the slice and the coslice must preserve their distinction.
private theorem not_fib_j : ¬ Fibration j := by
  intro hf
  obtain ⟨x, hx⟩ := (epi_iff_surjective j).1 hf.mem none
  change some x = none at hx
  cases hx

example : Fibration j.op ∧ ¬ Cofibration j.op ∧ WeakEquivalence j.op :=
  ⟨(fibration_op_iff j).2 inferInstance, fun h ↦ not_fib_j ((cofibration_op_iff j).1 h),
    (weakEquivalences_op_iff j).2 ⟨trivial⟩⟩

private abbrev s₀ : (Bool : Type) ⟶ Unit := j ≫ r
private abbrev inSlice : Over.mk s₀ ⟶ Over.mk r := Over.homMk j rfl
example : Cofibration inSlice ∧ ¬ Fibration inSlice ∧ WeakEquivalence inSlice :=
  ⟨(cofibrations_over_iff _ _).2 (inferInstance : Cofibration j),
    fun h ↦ not_fib_j ((fibrations_over_iff _ _).1 h), (weakEquivalences_over_iff _ _).2 ⟨trivial⟩⟩

private abbrev a₀ : (Unit : Type) ⟶ Bool := TypeCat.ofHom fun _ ↦ false
private abbrev inCoslice : Under.mk a₀ ⟶ Under.mk (a₀ ≫ j) := Under.homMk j rfl
example : letI := underModel (Unit : Type)
    Cofibration inCoslice ∧ ¬ Fibration inCoslice ∧ WeakEquivalence inCoslice := by
  let := underModel (Unit : Type)
  obtain ⟨hc, hf, hw⟩ := under_classes inCoslice
  exact ⟨hc.2 (inferInstance : Cofibration j), fun h ↦ not_fib_j (hf.1 h), hw.2 ⟨trivial⟩⟩

section Enriched

open LeanFormalizations.Quasicategories RightMappingComparison SimplicialCategoryGenerators SimplicialWalkingArrow
open LeanFormalizations.Quasicategories.EnrichedObjectInterval
open EnrichedCategory MonoidalCategory Opposite SSet
open scoped Simplicial
attribute [local instance] enrichedFunctorCategory

private abbrev pair := unitHoms Bool
private abbrev x : pair := false
private abbrev y : pair := true
private abbrev uniqueEdge : (x ⟶[SSet] y) _⦋0⦌ := PUnit.unit

-- The original endpoints differ in the total category, even though both land on the
-- same specified object and the entire projected walking arrow is constant.
example : atObject (C := W) .source ≫ edge uniqueEdge ≠ atObject (C := W) .target ≫ edge uniqueEdge ∧
    edge uniqueEdge ≫ collapse pair = collapse W ≫ atObject (C := pointShape) PUnit.unit := by
  refine ⟨?_, (vertical_edge_iff (collapse pair) uniqueEdge PUnit.unit rfl rfl).2 rfl⟩
  rw [source_edge, target_edge]; exact fun hw ↦ Bool.false_ne_true (congrArg (fun F ↦ (pointFunctorEquiv pair) F) hw)

-- A nonidentity *invertible* vertex of an endomorphism hom need not be vertical.
private abbrev disc := (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj (Bool : Type)
private def plus : disc ⊗ disc ⟶ disc where
  app _ := TypeCat.ofHom fun z ↦ z.1 ^^ z.2
  naturality _ _ _ := rfl
private def group : SCat.{0} := @EnrichedCat.of SSet.{0} _ _ Unit
  { Hom := fun _ _ ↦ disc
    id := fun _ ↦ SSet.const false
    comp := fun _ _ _ ↦ plus
    id_comp := by intro _ _; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro (_ | _) <;> rfl
    comp_id := by intro _ _; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro (_ | _) <;> rfl
    assoc := by
      intro _ _ _ _; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext
      rintro ⟨a,b,c⟩; exact Bool.xor_assoc a b c }
private abbrev star : group := ()
private abbrev flip : (star ⟶[SSet] star) _⦋0⦌ := true
example : IsIso (SimplicialComponents.homMk flip) ∧ edge flip ≫ 𝟙 group ≠ collapse W ≫ atObject star := by
  have h : SimplicialComponents.homMk flip ≫ SimplicialComponents.homMk flip = 𝟙 _ :=
    (SimplicialComponents.homMk_comp flip flip).trans (SimplicialComponents.homMk_id star)
  refine ⟨⟨⟨_, h, h⟩⟩, fun bad ↦ ?_⟩
  exact (by decide : true ≠ false) ((vertical_edge_iff (𝟙 group) flip star rfl rfl).1 bad)

end Enriched

section SourceDefinitions

-- Cisinski 2.2.11 uses the *joint* endpoint map in both definitions. A bare
-- Mathlib Cylinder or PathObject does not impose this: its IsGood field is needed.
variable {C : Type*} [Category* C] [ModelCategory C] {A X : C} (f g : A ⟶ X)

example : (∃ T : Cylinder A, T.IsGood ∧ Nonempty (T.LeftHomotopy f g)) ↔
    ∃ (I : C) (a b : A ⟶ I) (r : I ⟶ A) (H : I ⟶ X), a ≫ r = 𝟙 A ∧ b ≫ r = 𝟙 A ∧
      Cofibration (coprod.desc a b) ∧ WeakEquivalence r ∧ a ≫ H = f ∧ b ≫ H = g := by
  constructor
  · rintro ⟨T, ht, ⟨h⟩⟩
    exact ⟨T.I, T.i₀, T.i₁, T.π, h.h, T.i₀_π, T.i₁_π, ht.cofibration_i, T.weakEquivalence_π, h.h₀, h.h₁⟩
  · rintro ⟨I,a,b,r,H,h₀,h₁,hi,hr,e₀,e₁⟩
    exact ⟨{ I := I, i₀ := a, i₁ := b, π := r, i₀_π := h₀, i₁_π := h₁, weakEquivalence_π := hr },
      ⟨hi⟩, ⟨⟨H, e₀, e₁⟩⟩⟩

example : (∃ T : PathObject X, T.IsGood ∧ Nonempty (T.RightHomotopy f g)) ↔
    ∃ (I : C) (a b : I ⟶ X) (r : X ⟶ I) (H : A ⟶ I), r ≫ a = 𝟙 X ∧ r ≫ b = 𝟙 X ∧
      Fibration (prod.lift a b) ∧ WeakEquivalence r ∧ H ≫ a = f ∧ H ≫ b = g := by
  constructor
  · rintro ⟨T, ht, ⟨h⟩⟩
    exact ⟨T.P, T.p₀, T.p₁, T.ι, h.h, T.ι_p₀, T.ι_p₁, ht.fibration_p, T.weakEquivalence_ι, h.h₀, h.h₁⟩
  · rintro ⟨I,a,b,r,H,h₀,h₁,hi,hr,e₀,e₁⟩
    exact ⟨{ P := I, p₀ := a, p₁ := b, ι := r, ι_p₀ := h₀, ι_p₁ := h₁, weakEquivalence_ι := hr },
      ⟨hi⟩, ⟨⟨H, e₀, e₁⟩⟩⟩

end SourceDefinitions

end
end LeanFormalizations.RelativeIntervalTests
