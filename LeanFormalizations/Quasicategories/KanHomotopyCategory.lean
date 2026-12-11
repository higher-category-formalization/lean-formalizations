module

public import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
public import Mathlib.Logic.Relation

/-!
# The homotopy category of Kan complexes and edge transport

Morphisms are ordinary simplicial homotopy classes of maps between Kan
complexes. The homotopy relation is an equivalence relation on each hom-set,
so an isomorphism of classes has an actual simplicial homotopy inverse.
Transport along an edge of a left fibration gives a choice-independent
class between its actual Kan fibers.

[HTT Proposition 2.1.3.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L427-L500)
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- Objects of the homotopy category of Kan complexes. -/
structure KanHomotopyCategory where
  obj : SSet.{u}
  isKan : obj.KanComplex

namespace KanHomotopyCategory

attribute [instance] isKan

/-- Simplicial homotopy is preserved by precomposition. -/
theorem homotopy_precomp {A B C : SSet.{u}} (f : A ⟶ B)
    {g h : B ⟶ C} (H : SSet.Homotopy g h) :
    Nonempty (SSet.Homotopy (f ≫ g) (f ≫ h)) := by
  let ff := RelativeMorphism.botEquiv.symm f
  refine ⟨SSet.RelativeMorphism.Homotopy.precomp H ff ?_⟩
  exact Subcomplex.isInitialBot.hom_ext _ _

/-- Simplicial homotopy is preserved by postcomposition. -/
theorem homotopy_postcomp {A B C : SSet.{u}} {f g : A ⟶ B}
    (H : SSet.Homotopy f g) (h : B ⟶ C) :
    Nonempty (SSet.Homotopy (f ≫ h) (g ≫ h)) := by
  let hh := RelativeMorphism.botEquiv.symm h
  refine ⟨SSet.RelativeMorphism.Homotopy.postcomp H hh ?_⟩
  exact Subcomplex.isInitialBot.hom_ext _ _

/-- Composition in the homotopy category descends from composition of simplicial maps. -/
instance : Category.{u} KanHomotopyCategory.{u} where
  Hom X Y := Quot (fun f g : X.obj ⟶ Y.obj ↦ Nonempty (SSet.Homotopy f g))
  id X := Quot.mk _ (𝟙 X.obj)
  comp := Quot.map₂ (· ≫ ·)
    (fun f _ _ ⟨H⟩ ↦ homotopy_precomp f H)
    (fun _ _ g ⟨H⟩ ↦ homotopy_postcomp H g)
  id_comp f := by
    induction f using Quot.inductionOn with
    | _ f => exact congrArg (Quot.mk _) (Category.id_comp f)
  comp_id f := by
    induction f using Quot.inductionOn with
    | _ f => exact congrArg (Quot.mk _) (Category.comp_id f)
  assoc f g h := by
    induction f using Quot.inductionOn with
    | _ f =>
      induction g using Quot.inductionOn with
      | _ g =>
        induction h using Quot.inductionOn with
        | _ h => exact congrArg (Quot.mk _) (Category.assoc f g h)

/-- The homotopy class of a simplicial map between Kan complexes. -/
@[expose]
def classOf {X Y : KanHomotopyCategory.{u}} (f : X.obj ⟶ Y.obj) : X ⟶ Y :=
  Quot.mk _ f

@[simp]
theorem classOf_id (X : KanHomotopyCategory.{u}) : classOf (𝟙 X.obj) = 𝟙 X := rfl

@[simp]
theorem classOf_comp {X Y Z : KanHomotopyCategory.{u}} (f : X.obj ⟶ Y.obj)
    (g : Y.obj ⟶ Z.obj) : classOf (f ≫ g) = classOf f ≫ classOf g := rfl

/-- Equality of two homotopy classes between Kan complexes is witnessed by an
ordinary simplicial homotopy of the given representatives. -/
theorem classOf_eq_iff_homotopy {X Y : KanHomotopyCategory.{u}} (f g : X.obj ⟶ Y.obj) :
    classOf f = classOf g ↔ Nonempty (SSet.Homotopy f g) :=
  ⟨fun h ↦ (equivalence_simplicialHomotopy X.obj Y.obj).eqvGen_iff.mp (Quot.eqvGen_exact h),
    fun h ↦ Quot.sound h⟩

/-- An isomorphism class is represented by a simplicial homotopy equivalence. -/
theorem isIso_classOf_iff_hasSimplicialHomotopyInverse
    {X Y : KanHomotopyCategory.{u}} (f : X.obj ⟶ Y.obj) :
    IsIso (classOf f) ↔ HasSimplicialHomotopyInverse f := by
  constructor
  · intro he
    let : IsIso (classOf f) := he
    let e := asIso (classOf f)
    obtain ⟨g, hg⟩ := Quot.mk_surjective e.inv
    refine ⟨g, ?_, ?_⟩
    · apply (classOf_eq_iff_homotopy _ _).mp
      rw [classOf_comp, classOf_id]
      change e.hom ≫ classOf g = 𝟙 X
      rw [show classOf g = e.inv from hg, e.hom_inv_id]
    · apply (classOf_eq_iff_homotopy _ _).mp
      rw [classOf_comp, classOf_id]
      change classOf g ≫ e.hom = 𝟙 Y
      rw [show classOf g = e.inv from hg, e.inv_hom_id]
  · rintro ⟨g, h₀, h₁⟩
    refine ⟨⟨classOf g, ?_, ?_⟩⟩
    · rw [← classOf_comp, ← classOf_id, classOf_eq_iff_homotopy]
      exact h₀
    · rw [← classOf_comp, ← classOf_id, classOf_eq_iff_homotopy]
      exact h₁

/-- The actual vertex fiber of a left fibration is an object of the
homotopy category of Kan complexes. -/
@[expose]
noncomputable def vertexFiber {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p) (v : (Δ[0] : SSet.{u}) ⟶ Y) :
    KanHomotopyCategory.{u} := by
  let : KanComplex (Δ[0] : SSet.{u}) := kanComplex_standardPoint
  exact ⟨pullback p v, kanComplex_pullback_of_leftFibrations p hp v⟩

/-- Transport along an edge gives a homotopy class between its two vertex fibers. -/
@[expose]
noncomputable def edgeTransportClass {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : leftFibrations p) (g : (Δ[1] : SSet.{u}) ⟶ Y)
    (s : pullback p (stdSimplex.δ (1 : Fin 2) ≫ g) ⟶ sectionSpace p g) :
    vertexFiber p hp (stdSimplex.δ (1 : Fin 2) ≫ g) ⟶
      vertexFiber p hp (stdSimplex.δ (0 : Fin 2) ≫ g) :=
  classOf (s ≫ edgeSectionEvaluation p g 0)

/-- Every section of source evaluation gives the same transport class. -/
theorem edgeTransportClass_eq {X Y : SSet.{u}} (p : X ⟶ Y) (hp : leftFibrations p)
    (g : Δ[1] ⟶ Y)
    {s t : pullback p (stdSimplex.δ (1 : Fin 2) ≫ g) ⟶ sectionSpace p g}
    (hs : s ≫ edgeSectionEvaluation p g 1 = 𝟙 _)
    (ht : t ≫ edgeSectionEvaluation p g 1 = 𝟙 _) :
    edgeTransportClass p hp g s = edgeTransportClass p hp g t := by
  obtain ⟨H, h₀, h₁⟩ := exists_edgeTransport_coherentHomotopy_of_sections p hp g hs ht
  exact (classOf_eq_iff_homotopy _ _).2 ⟨homotopyOfCoherentCylinder H h₀ h₁⟩

/-- HTT Proposition 2.1.3.1. A left fibration is Kan exactly when transport
along each edge is an isomorphism in the homotopy category of Kan complexes. -/
theorem fibration_iff_isIso_edgeTransportClass
    {X Y : SSet.{u}} (p : X ⟶ Y) (hp : leftFibrations p) :
    Fibration p ↔ ∀ g : Δ[1] ⟶ Y,
      ∃ s : pullback p (stdSimplex.δ (1 : Fin 2) ≫ g) ⟶ sectionSpace p g,
        s ≫ edgeSectionEvaluation p g 1 = 𝟙 _ ∧ IsIso (edgeTransportClass p hp g s) := by
  rw [fibration_iff_edgeTransport_homotopyInverse p hp]
  constructor
  · intro h g
    obtain ⟨s, hs, hInv⟩ := h g
    exact ⟨s, hs, (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hInv⟩
  · intro h g
    obtain ⟨s, hs, hIso⟩ := h g
    exact ⟨s, hs, (isIso_classOf_iff_hasSimplicialHomotopyInverse _).1 hIso⟩

end KanHomotopyCategory

end LeanFormalizations.Quasicategories
