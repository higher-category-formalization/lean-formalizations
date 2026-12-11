module

public import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import LeanFormalizations.Quasicategories.OvercategoryRightFibration

/-!
# Right cones on categorically small diagrams

Changing the shape of a diagram along a categorical equivalence preserves
whether it admits a right cone. A cone on the restricted diagram gives a map
into the point overcategory of its apex. The categorical equivalence of shapes
lifts that map up to isomorphism, and coherent isomorphism lifting makes the
new cone restrict to the prescribed diagram. This yields HTT Remark 5.3.1.16.
-/

public section

open CategoryTheory MonoidalClosed SSet
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

/-- A diagram has a right cone exactly when its restriction along a
categorical equivalence of shapes has a right cone. -/
theorem exists_rightCone_iff_precomp_of_categoricalEquivalence {K L C : SSet.{u}}
    [C.Quasicategory] {f : K ⟶ L} (hf : categoricalEquivalences f) (d : L ⟶ C) :
    (∃ c : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ C, simplicialJoinInl L Δ[0] ≫ c = d) ↔
      ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C, simplicialJoinInl K Δ[0] ≫ c = f ≫ d := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c, ?_⟩
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, hc]
  · rintro ⟨c, hc⟩
    let P := (Δ[0] : SSet.{u})
    let apex := simplicialJoinInr K P ≫ c
    let adj := simplicialJoinUnderRightAdjunction P
    let a : (simplicialJoinUnderRight P).obj K ⟶ Under.mk apex := Under.homMk c rfl
    let r : K ⟶ leftJoinExtensions apex := (adj.homEquiv K (Under.mk apex)) a
    let π := leftJoinExtensionsProjection apex
    have hr : r ≫ π = f ≫ d := (simplicialJoinUnderRight_homEquiv_projection a).trans hc
    have : (leftJoinExtensions apex).Quasicategory := quasicategory_leftJoinExtensions apex
    obtain ⟨z, hz⟩ := (hf (leftJoinExtensions apex)).surjective (functionSpaceIsoClass r)
    obtain ⟨s, rfl⟩ := functionSpaceIsoClass_surjective L (leftJoinExtensions apex) z
    have hs := (pre_functionSpaceIsoClass f s).symm.trans hz
    let T := hoFunctor ⋙ isomorphismClasses
    have hπ := congrArg (T.map ((ihom K).map π)) hs
    rw [post_functionSpaceIsoClass, post_functionSpaceIsoClass, hr, Category.assoc] at hπ
    have hd : functionSpaceIsoClass (s ≫ π) = functionSpaceIsoClass d := by
      apply (hf C).injective
      rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass]
      exact hπ
    let b := (adj.homEquiv L (Under.mk apex)).symm s
    let cone : simplicialJoin L P ⟶ C := b.right
    have hb : simplicialJoinInl L P ≫ cone = s ≫ π := by
      change simplicialJoinInl L P ≫ b.right = _
      rw [← simplicialJoinUnderRight_homEquiv_projection b]
      exact congrArg (fun t : L ⟶ leftJoinExtensions apex => t ≫ π)
        ((adj.homEquiv L (Under.mk apex)).apply_symm_apply s)
    let : Mono (simplicialJoinInl L P) := mono_rightConeInclusion L
    exact exists_extension_of_functionSpaceIsoClass_eq (simplicialJoinInl L P) cone d
      ((congrArg functionSpaceIsoClass hb).trans hd)

/-- The property that all diagrams of a shape have right cones is invariant
under a categorical equivalence of shapes. -/
theorem forall_exists_rightCone_iff_of_categoricalEquivalence {K L C : SSet.{u}}
    [C.Quasicategory] {f : K ⟶ L} (hf : categoricalEquivalences f) :
    (∀ d : K ⟶ C, ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C, simplicialJoinInl K Δ[0] ≫ c = d) ↔
    (∀ d : L ⟶ C, ∃ c : simplicialJoin L (Δ[0] : SSet.{u}) ⟶ C, simplicialJoinInl L Δ[0] ≫ c = d) := by
  constructor
  · intro h d
    exact (exists_rightCone_iff_precomp_of_categoricalEquivalence hf d).2 (h (f ≫ d))
  · intro h d
    obtain ⟨z, hz⟩ := (hf C).surjective (functionSpaceIsoClass d)
    obtain ⟨p, rfl⟩ := functionSpaceIsoClass_surjective L C z
    obtain ⟨c, hc⟩ := (exists_rightCone_iff_precomp_of_categoricalEquivalence hf p).1 (h p)
    let : Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) := mono_rightConeInclusion K
    apply exists_extension_of_functionSpaceIsoClass_eq (simplicialJoinInl K Δ[0]) c d
    rw [hc]
    exact (pre_functionSpaceIsoClass f p).symm.trans hz

/-- A diagram in a `κ`-filtered quasicategory has a right cone whenever its
shape is joined to a `κ`-small one by a zigzag of categorical equivalences
(HTT Remark 5.3.1.16). -/
theorem IsKappaFiltered.extend_of_categoricallySmall {K L C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaFiltered C κ) (hL : IsKappaSmall L κ)
    (e : Relation.EqvGen (fun A B : SSet.{u} => ∃ f : A ⟶ B, categoricalEquivalences f) K L)
    (d : K ⟶ C) : ∃ c : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ C, simplicialJoinInl K Δ[0] ≫ c = d := by
  have : C.Quasicategory := hC.quasicategory
  let P (A : SSet.{u}) : Prop :=
    ∀ p : A ⟶ C, ∃ c : simplicialJoin A (Δ[0] : SSet.{u}) ⟶ C, simplicialJoinInl A Δ[0] ≫ c = p
  have transport {A B : SSet.{u}}
      (h : Relation.EqvGen (fun Y Z : SSet.{u} => ∃ f : Y ⟶ Z, categoricalEquivalences f) A B) :
      P A ↔ P B := by
    induction h with
    | rel _ _ h =>
        obtain ⟨f, hf⟩ := h
        exact forall_exists_rightCone_iff_of_categoricalEquivalence (C := C) hf
    | refl _ => rfl
    | symm _ _ _ h => exact h.symm
    | trans _ _ _ _ _ h₁ h₂ => exact h₁.trans h₂
  exact (transport e).2 (hC.extend hL) d

end LeanFormalizations.Quasicategories
