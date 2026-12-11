module

public import LeanFormalizations.CompleteSegalSpaces.Basic
public import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

/-!
# A discrete complete Segal space

A constant simplicial space on a discrete simplicial set satisfies the
matching, Segal, and completeness conditions of Riehl–Verity E.2.1.
-/

public section

open CategoryTheory Functor Opposite HomotopicalAlgebra MorphismProperty
open SSet.modelCategoryQuillen
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- The constant simplicial space with discrete value `A`. -/
abbrev constantDiscrete (A : Type u) : BisimplicialSet.{u} :=
  (SimplicialObject.const SSet.{u}).obj ((SimplicialObject.const (Type u)).obj A)

private def constantWeightIso (A : Type u) (K : SSet.{u}) :
    horizontalWeightedLimit (constantDiscrete A) K ≅
      (SimplicialObject.const (Type u)).obj (K ⟶ (SimplicialObject.const (Type u)).obj A) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun {d e} α ↦ by
    apply ConcreteCategory.hom_ext
    intro f
    change f ≫ whiskerLeft (constantDiscrete A)
      ((evaluation SimplexCategoryᵒᵖ (Type u)).map α) = f
    have h : whiskerLeft (constantDiscrete A)
        ((evaluation SimplexCategoryᵒᵖ (Type u)).map α) = 𝟙 _ := by
      ext x a
      rfl
    rw [h]
    exact Category.comp_id (f : K ⟶ horizontalColumn (constantDiscrete A) d))

private theorem isIso_restriction_of_const_maps {A : Type u} {K L : SSet.{u}} (i : K ⟶ L)
    (k : K _⦋0⦌)
    (hK : ∀ f : K ⟶ (SimplicialObject.const (Type u)).obj A, ∃ a : A, f = SSet.const a)
    (hL : ∀ f : L ⟶ (SimplicialObject.const (Type u)).obj A, ∃ a : A, f = SSet.const a) :
    IsIso (horizontalRestriction (constantDiscrete A) i) := by
  apply (NatTrans.isIso_iff_isIso_app _).2
  intro d
  apply (isIso_iff_bijective _).2
  change Function.Bijective (fun f : L ⟶ (SimplicialObject.const (Type u)).obj A ↦ i ≫ f)
  constructor
  · intro f g hfg
    obtain ⟨a, rfl⟩ := hL f
    obtain ⟨b, rfl⟩ := hL g
    change i ≫ SSet.const (Y := (SimplicialObject.const (Type u)).obj A) a =
      i ≫ SSet.const b at hfg
    rw [SSet.comp_const, SSet.comp_const] at hfg
    have hab : a = b := ConcreteCategory.congr_hom (congr_app hfg (op ⦋0⦌)) k
    rw [hab]
  · intro f
    obtain ⟨a, rfl⟩ := hK f
    exact ⟨SSet.const a, SSet.comp_const (Z := (SimplicialObject.const (Type u)).obj A) i a⟩

private theorem coherentIso_hom_to_const {A : Type u}
    (f : SSet.coherentIso.{u} ⟶ (SimplicialObject.const (Type u)).obj A) :
    f = SSet.const (f.app _ SSet.coherentIso.x₀) := by
  have h01 : f.app _ SSet.coherentIso.x₀ = f.app _ SSet.coherentIso.x₁ := by
    have hs := f.naturality_apply (SimplexCategory.δ (1 : Fin 2)).op SSet.coherentIso.hom.edge
    have ht := f.naturality_apply (SimplexCategory.δ (0 : Fin 2)).op SSet.coherentIso.hom.edge
    change f.app _ (SSet.coherentIso.δ 1 SSet.coherentIso.hom.edge) = _ at hs
    change f.app _ (SSet.coherentIso.δ 0 SSet.coherentIso.hom.edge) = _ at ht
    rw [SSet.coherentIso.hom.src_eq] at hs
    rw [SSet.coherentIso.hom.tgt_eq] at ht
    exact hs.trans ht.symm
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  let v : d ⟶ op ⦋0⦌ := (SimplexCategory.const ⦋0⦌ d.unop 0).op
  have ha := f.naturality_apply v a
  change f.app _ (SSet.coherentIso.map v a) = f.app d a at ha
  change f.app d a = f.app _ SSet.coherentIso.x₀
  rw [← ha]
  let x := SSet.coherentIso.map v a
  change f.app _ x = f.app _ SSet.coherentIso.x₀
  cases h : WalkingIso.equivBool (nerveEquiv x) with
  | false =>
    have hx : x = SSet.coherentIso.x₀ :=
      nerveEquiv.injective (WalkingIso.equivBool.injective h)
    rw [hx]
  | true =>
    have hx : x = SSet.coherentIso.x₁ :=
      nerveEquiv.injective (WalkingIso.equivBool.injective h)
    rw [hx, h01]

/-- A constant simplicial space on a discrete simplicial set is complete Segal. -/
theorem isCompleteSegalSpaceSpec_constantDiscrete (A : Type u) :
    IsCompleteSegalSpaceSpec (constantDiscrete A) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro n
    let e := constantWeightIso A ((∂Δ[n] : SSet.{u}))
    apply (SSet.modelCategoryQuillen.fibration_iff _).2
    apply ((J.rlp).cancel_right_of_respectsIso (matchingMap (constantDiscrete A) n) e.hom).mp
    exact (SSet.modelCategoryQuillen.fibration_iff _).1 (SSet.fibration_of_const _)
  · intro n i _ _
    let : IsIso (horizontalRestriction (constantDiscrete A) Λ[n + 2, i].ι) :=
      isIso_restriction_of_const_maps _ (SSet.horn.distinguishedVertex i)
        (fun f ↦ ⟨_, SSet.horn.hom_to_const_eq i f⟩)
        (fun f ↦ ⟨_, SSet.stdSimplex.hom_to_const_eq f⟩)
    exact rlp_of_isIso I (horizontalRestriction (constantDiscrete A) Λ[n + 2, i].ι)
  · let : IsIso (horizontalRestriction (constantDiscrete A) SSet.coherentIso.sourceInclusion) :=
      isIso_restriction_of_const_maps _ (SSet.stdSimplex.obj₀Equiv.symm 0)
        (fun f ↦ ⟨_, SSet.stdSimplex.hom_to_const_eq f⟩)
        (fun f ↦ ⟨_, coherentIso_hom_to_const f⟩)
    exact rlp_of_isIso I (horizontalRestriction (constantDiscrete A) SSet.coherentIso.sourceInclusion)

/-- There exists a complete Segal space with a nontrivial set of objects. -/
example : ∃ X : CompleteSegalSpace.{0}, Nontrivial ((X.obj.obj (op ⦋0⦌)) _⦋0⦌) :=
  ⟨⟨constantDiscrete Bool, isCompleteSegalSpaceSpec_constantDiscrete Bool⟩,
    inferInstanceAs (Nontrivial Bool)⟩

end LeanFormalizations.CompleteSegalSpaces
