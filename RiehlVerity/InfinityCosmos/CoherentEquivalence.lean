module

public import RiehlVerity.InfinityCosmos.CoherentEndpointPair
public import RiehlVerity.InfinityCosmos.RepresentableEquivalenceOfInverse
public import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences

import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence

/-!
# The three criteria for equivalence in an ∞-cosmos

Emily Riehl and Dominic Verity, *Elements of ∞-Category Theory*,
[1.2.15](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=34) and [1.4.7](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=49).
Apply the inverse equations in represented function spaces to the identity
vertices. In the other direction the two actual cotensor evaluations give
the required homotopies at every probe, with the same inverse throughout.

Mathlib's [enriched representables](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L212-L213)
and [simplicial homs](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialCategory/Basic.lean#L65-L66)
are by Joël Riou (copyright 2024 Joël Riou).
[Vertices from the tensor unit](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L80-L87)
are by Joël Riou and Jack McKoen (copyright 2024 Joël Riou).
[Closed structure](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L267-L269)
is by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou
(copyright 2020 Kim Morrison). Apache-2.0 is reproduced in
`LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Enriched MonoidalCategory MonoidalClosed SimplicialCategory SSet Opposite
open CartesianMonoidalCategory (lift)
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory Quasicategories

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
    {X A B : C}

private theorem unit_comparison (X A : C) :
    ((SimplicialCotensor.unit A).homIso X).hom = curry (λ_ (sHom X A)).hom := by
  change cotensorComparison (eId SSet.{v} A) X = _
  simp only [cotensorComparison, braiding_tensorUnit_left, Category.assoc, e_comp_id,
    Category.comp_id]

/-- Representing either actual cotensor endpoint is evaluation at that vertex. -/
theorem coherentEvaluation_map (X A : C) (i : coherentIso.{v} _⦋0⦌) :
    let T := K.cotensor coherentIso A
    (T.homIso X).hom ≫ coherentIsoEvaluation (sHom X A) i =
      (eCoyoneda SSet.{v} X).map (T.restrict (SimplicialCotensor.unit A) (SSet.const i)) := by
  intro T
  let j : 𝟙_ SSet.{v} ⟶ coherentIso := SSet.const i
  have h := T.homIso_restrict (SimplicialCotensor.unit A) j X
  rw [unit_comparison] at h
  have e := congrArg uncurry h
  erw [uncurry_natural_left, uncurry_curry, uncurry_pre_app] at e
  have r := congrArg (fun f ↦ (λ_ (sHom X T.obj)).inv ≫ f) e
  erw [← leftUnitor_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id] at r
  rw [comp_coherentIsoEvaluation]
  exact r.symm

private theorem post_identity (f : X ⟶ A) :
    ((eCoyoneda SSet.{v} X).map f).app (op ⦋0⦌) (homEquiv' X X (𝟙 X)) = homEquiv' X A f := by
  have h : eHomEquiv SSet.{v} (𝟙 X) ≫ eHomWhiskerLeft SSet.{v} X f =
      eHomEquiv SSet.{v} f := by
    rw [eHomEquiv_id, eHomWhiskerLeft]
    ext n x
    exact congrArg (fun p ↦ p.app n ((eHomEquiv SSet.{v} f).app n x)) (e_id_comp SSet.{v} X A)
  exact congrArg (SSet.unitHomEquiv _) h

private theorem cylinder_at_identity {a b : X ⟶ A}
    (h : functionSpaceIsoClass ((eCoyoneda SSet.{v} X).map a) =
      functionSpaceIsoClass ((eCoyoneda SSet.{v} X).map b)) :
    ∃ k : X ⟶ (K.cotensor coherentIso A).obj,
      k ≫ K.coherentSourceEvaluation A = a ∧ k ≫ K.coherentTargetEvaluation A = b := by
  let := K.functorSpaceQuasicategory X A
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    (A := sHom X X) (B := sHom X A) h
  let e := homEquiv' X X (𝟙 X)
  let d : coherentIso.{v} ⟶ sHom X A := lift (SSet.const e) (𝟙 _) ≫ H
  have atVertex (i : coherentIso.{v} _⦋0⦌) (f : X ⟶ A)
      (hi : lift (𝟙 _) (SSet.const i) ≫ H = (eCoyoneda SSet.{v} X).map f) :
      d.app _ i = homEquiv' X A f := by
    rw [← post_identity f, ← hi]
    change H.app _ (((SSet.const e : coherentIso ⟶ _).app _ i), i) =
      H.app _ (e, (SSet.const i : sHom X X ⟶ _).app _ e)
    simp
  let T := K.cotensor coherentIso A
  refine ⟨(T.homEquiv X).symm d, (homEquiv' X A).injective ?_,
    (homEquiv' X A).injective ?_⟩
  · rw [← K.coherentSourceEvaluation_homEquiv, Equiv.apply_symm_apply]
    exact atVertex _ _ h₀
  · rw [← K.coherentTargetEvaluation_homEquiv, Equiv.apply_symm_apply]
    exact atVertex _ _ h₁

/-- The two ordered homotopies of Elements (1.2.16), with the specified inverse. -/
@[expose] def CoherentInverse (f : A ⟶ B) (g : B ⟶ A) : Prop :=
  ∃ (α : A ⟶ (K.cotensor coherentIso A).obj) (β : B ⟶ (K.cotensor coherentIso B).obj),
    α ≫ K.coherentSourceEvaluation A = 𝟙 A ∧
    α ≫ K.coherentTargetEvaluation A = f ≫ g ∧
    β ≫ K.coherentSourceEvaluation B = g ≫ f ∧
    β ≫ K.coherentTargetEvaluation B = 𝟙 B

/-- 1.4.7(ii) ⇒ (iii). Use the represented isomorphisms at A and B. -/
theorem coherentInverse_of_isos {f : A ⟶ B} {g : B ⟶ A}
    (η : 𝟙 (of A) ≅ ofHom f ≫ ofHom g) (ε : ofHom g ≫ ofHom f ≅ 𝟙 (of B)) :
    K.CoherentInverse f g := by
  obtain ⟨α, h₀, h₁⟩ := K.cylinder_at_identity (a := 𝟙 A) (b := f ≫ g)
    (postcomposition_isoClass_eq A η)
  obtain ⟨β, k₀, k₁⟩ := K.cylinder_at_identity (a := g ≫ f) (b := 𝟙 B)
    (postcomposition_isoClass_eq B ε)
  exact ⟨α, β, h₀, h₁, k₀, k₁⟩

/-- 1.4.7(iii) ⇒ (i), keeping postcomposition by the original g as inverse.
Both witnesses come from the given cotensor homotopies by the canonical comparison. -/
theorem coherentInverse_at_probe {f : A ⟶ B} {g : B ⟶ A} (h : K.CoherentInverse f g) (X : C) :
    let F := eCoyoneda SSet.{v} X
    ∃ (a : sHom X A ⟶ (ihom coherentIso).obj (sHom X A))
      (b : sHom X B ⟶ (ihom coherentIso).obj (sHom X B)),
      a ≫ coherentIsoEvaluation _ coherentIso.x₀ = 𝟙 _ ∧
      a ≫ coherentIsoEvaluation _ coherentIso.x₁ = F.map f ≫ F.map g ∧
      b ≫ coherentIsoEvaluation _ coherentIso.x₀ = F.map g ≫ F.map f ∧
      b ≫ coherentIsoEvaluation _ coherentIso.x₁ = 𝟙 _ := by
  intro F
  obtain ⟨α, β, h₀, h₁, k₀, k₁⟩ := h
  refine ⟨F.map α ≫ ((K.cotensor coherentIso A).homIso X).hom,
    F.map β ≫ ((K.cotensor coherentIso B).homIso X).hom, ?_, ?_, ?_, ?_⟩
  all_goals erw [Category.assoc, K.coherentEvaluation_map, ← Functor.map_comp]
  · exact (congrArg F.map h₀).trans (F.map_id A)
  · exact (congrArg F.map h₁).trans (F.map_comp f g)
  · exact (congrArg F.map k₀).trans (F.map_comp g f)
  · exact (congrArg F.map k₁).trans (F.map_id B)

theorem isRepresentableEquivalence_of_coherentInverse {f : A ⟶ B} {g : B ⟶ A}
    (h : K.CoherentInverse f g) : IsRepresentableEquivalence f := by
  intro X
  let := K.functorSpaceQuasicategory X A
  let := K.functorSpaceQuasicategory X B
  exact (categoricalEquivalences_iff_hasCoherentHomotopyInverse
    (A := sHom X A) (B := sHom X B) _).mpr
      ⟨(eCoyoneda SSet.{v} X).map g, K.coherentInverse_at_probe h X⟩

/-- Elements 1.2.15. The inverse and both homotopies live in the original cosmos. -/
theorem isRepresentableEquivalence_iff_coherentInverse (f : A ⟶ B) :
    IsRepresentableEquivalence f ↔ ∃ g : B ⟶ A, K.CoherentInverse f g := by
  constructor
  · intro h
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := (isRepresentableEquivalence_iff_exists_inverse K f).mp h
    exact ⟨g, K.coherentInverse_of_isos η ε⟩
  · rintro ⟨g, h⟩
    exact K.isRepresentableEquivalence_of_coherentInverse h

/-- Elements 1.4.7. The representable, homotopy 2-categorical and coherent criteria agree. -/
theorem equivalence_criteria (f : A ⟶ B) :
    (IsRepresentableEquivalence f ↔ ∃ g : B ⟶ A,
      Nonempty (𝟙 (of A) ≅ ofHom f ≫ ofHom g) ∧ Nonempty (ofHom g ≫ ofHom f ≅ 𝟙 (of B))) ∧
    (IsRepresentableEquivalence f ↔ ∃ g : B ⟶ A, K.CoherentInverse f g) :=
  ⟨isRepresentableEquivalence_iff_exists_inverse K f,
    K.isRepresentableEquivalence_iff_coherentInverse f⟩

end LeanFormalizations.InfinityCosmos
