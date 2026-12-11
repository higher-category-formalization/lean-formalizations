module

public import LeanFormalizations.CompleteSegalSpaces.RelativeHorizontalRestriction
public import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
public import Mathlib.CategoryTheory.Monoidal.ExternalProduct.Basic

import LeanFormalizations.CompleteSegalSpaces.ModelComparison
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Exterior pushout-product tests for Reedy fibrations

The exterior product with a fixed horizontal weight is left adjoint to
the horizontal weighted limit. The parametrized adjunction identifies
lifting against a relative weighted restriction with lifting against
the corresponding exterior pushout product. This expresses the Reedy
fibration test of Riehl–Verity, *Elements of ∞-Category Theory*,
C.2.8–C.2.9, C.4.15 and C.5.5 as an ambient right lifting class.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor Limits MorphismProperty MonoidalCategory Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- The exterior product of horizontal and vertical simplicial sets.
Its bidegree `(m,d)` at `K,A` is `K_m × A_d`. -/
abbrev simplicialSpaceExternalProduct :
    SSet.{u} ⥤ SSet.{u} ⥤ BisimplicialSet.{u} :=
  externalProductBifunctorCurried SimplexCategoryᵒᵖ SimplexCategoryᵒᵖ (Type u)

/-- Horizontal weighted limits are contravariantly functorial in the weight. -/
def horizontalWeightedLimits : SSet.{u}ᵒᵖ ⥤ BisimplicialSet.{u} ⥤ SSet.{u} where
  obj K := horizontalWeightedLimitFunctor K.unop
  map i := horizontalRestrictionNatTrans i.unop
  map_id K := by
    ext X d x
    exact Category.id_comp _
  map_comp i j := by
    ext X d x
    exact Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
private def externalProductHomEquiv (K A : SSet.{u}) (X : BisimplicialSet.{u}) :
    ((simplicialSpaceExternalProduct.obj K).obj A ⟶ X) ≃
      (A ⟶ horizontalWeightedLimit X K) where
  toFun f :=
    { app d := ↾fun a ↦
        { app m := ↾fun k ↦ (f.app m).app d (k, a)
          naturality m n i := by
            apply ConcreteCategory.hom_ext
            intro k
            let ka : (((simplicialSpaceExternalProduct.obj K).obj A).obj m).obj d := (k, a)
            exact ConcreteCategory.congr_hom (NatTrans.congr_app (f.naturality i) d) ka }
      naturality d e j := by
        apply ConcreteCategory.hom_ext
        intro a
        apply NatTrans.ext
        funext m
        apply ConcreteCategory.hom_ext
        intro k
        let ka : (((simplicialSpaceExternalProduct.obj K).obj A).obj m).obj d := (k, a)
        exact ConcreteCategory.congr_hom ((f.app m).naturality j) ka }
  invFun f :=
    { app m :=
        { app d := ↾fun x ↦ ((f.app d) x.2).app m x.1
          naturality d e j := by
            apply ConcreteCategory.hom_ext
            rintro ⟨k, a⟩
            have h := ConcreteCategory.congr_hom (f.naturality j) a
            exact ConcreteCategory.congr_hom (NatTrans.congr_app h m) k }
      naturality m n i := by
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        rintro ⟨k, a⟩
        exact ConcreteCategory.congr_hom (((f.app d) a).naturality i) k }
  left_inv f := by ext m d ⟨k, a⟩; rfl
  right_inv f := by ext d a; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Exterior products and the existing horizontal weighted limits form a
parametrized adjunction. -/
@[no_expose]
def simplicialSpaceExternalProductAdjunction :
    simplicialSpaceExternalProduct.{u} ⊣₂ horizontalWeightedLimits.{u} :=
  ParametrizedAdjunction.mk'
    (fun K ↦ Adjunction.mkOfHomEquiv
      { homEquiv := externalProductHomEquiv K
        homEquiv_naturality_left_symm := by
          intro A B X i f
          ext m d ⟨k, a⟩
          rfl
        homEquiv_naturality_right := by
          intro A X Y f g
          ext d a
          rfl }) (by
    intro K L i A X f
    simp only [Adjunction.mkOfHomEquiv_homEquiv]
    ext d a
    rfl)

set_option backward.isDefEq.respectTransparency false in
/-- A lift against relative horizontal restriction is equivalent to
a lift from the exterior pushout product into the original map. -/
theorem relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct
    {K L A B : SSet.{u}} (i : K ⟶ L) (j : A ⟶ B)
    {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) :
    HasLiftingProperty j (relativeHorizontalRestriction f i) ↔
      HasLiftingProperty (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct i j).ι f := by
  let P := Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct i j
  let Q := Functor.PullbackObjObj.ofHasPullback horizontalWeightedLimits i f
  have hQ : Q.π = relativeHorizontalRestriction f i := by
    apply pullback.hom_ext
    · exact (Q.π_fst).trans (relativeHorizontalRestriction_fst f i).symm
    · exact (Q.π_snd).trans (relativeHorizontalRestriction_snd f i).symm
  exact (hQ ▸ (simplicialSpaceExternalProductAdjunction.hasLiftingProperty_iff P Q)).symm

/-- The exterior pushout products of horizontal boundaries with vertical
horns generate the Reedy right lifting test. -/
noncomputable def reedyGeneratingTrivialCofibrations : MorphismProperty BisimplicialSet.{u} :=
  .ofHoms (fun a : ℕ × (m : ℕ) × Fin (m + 2) ↦
    (Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct
      (SSet.boundary.{u} a.1).ι (SSet.horn.{u} (a.2.1 + 1) a.2.2).ι).ι)

set_option backward.isDefEq.respectTransparency false in
/-- Reedy fibrations are exactly the maps with the right lifting property
against the exterior pushout products of horizontal boundaries and
vertical horns. -/
theorem isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp
    {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) :
    IsReedyFibration f ↔ reedyGeneratingTrivialCofibrations.rlp f := by
  rw [isReedyFibration_iff_relativeHorizontalRestriction_boundary]
  constructor
  · intro h P Q j hj
    rcases hj with ⟨⟨n, m, i⟩⟩
    exact (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct
      (SSet.boundary n).ι (SSet.horn (m + 1) i).ι f).1
      ((SSet.modelCategoryQuillen.fibration_iff _).1 (h n) _
        (SSet.modelCategoryQuillen.horn_ι_mem_J (m + 1) i))
  · intro h n
    apply (SSet.modelCategoryQuillen.fibration_iff _).2
    intro A B j hj
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
    obtain ⟨m, ⟨i⟩⟩ := hj
    let pp := Functor.PushoutObjObj.ofHasPushout simplicialSpaceExternalProduct
      (SSet.boundary.{u} n).ι (SSet.horn.{u} (m + 1) i).ι
    have hh : reedyGeneratingTrivialCofibrations pp.ι :=
      MorphismProperty.ofHoms.mk (⟨n, m, i⟩ : ℕ × (k : ℕ) × Fin (k + 2))
    exact (relativeHorizontalRestriction_hasLiftingProperty_iff_externalPushoutProduct
      (SSet.boundary n).ι (SSet.horn (m + 1) i).ι f).2 (h pp.ι hh)

-- Glue the two exterior faces of the boundary–horn product over the
-- walking arrow. The lift keeps both face restrictions and its image.
set_option backward.isDefEq.respectTransparency false in
example :
    let V := CategoryTheory.nerve (ULift.{0} (Fin 2))
    let U := SSet.coherentIso.{0} ⨯ V
    let r : U ⟶ V := prod.snd
    let X := coherentNerve.obj U
    let f := coherentNerve.map r
    let K := (Δ[1] : SSet.{0})
    let j := (SSet.horn.{0} 1 (0 : Fin 2)).ι
    let i := (SSet.boundary.{0} 1).ι
    let F := simplicialSpaceExternalProduct.{0}
    let P := Functor.PushoutObjObj.ofHasPushout F i j
    let w : (horizontalWeightedLimit X K).obj (op ⦋0⦌) :=
      prod.lift (SSet.const SSet.coherentIso.x₁) (SSet.stdSimplex.isoNerve 1).hom ≫
        coherentNerveCompRowZeroIso.inv.app U
    let a : (F.obj K).obj K ⟶ X :=
      simplicialSpaceExternalProductAdjunction.homEquiv.symm (SSet.const w)
    let top := P.isPushout.desc ((F.obj K).map j ≫ a) ((F.map i).app K ≫ a)
      (by rw [← Category.assoc, ← Category.assoc, (F.map i).naturality])
    ∃ l, P.ι ≫ l = top ∧ l ≫ f = a ≫ f ∧
      P.inl ≫ P.ι ≫ l = (F.obj K).map j ≫ a ∧
      P.inr ≫ P.ι ≫ l = (F.map i).app K ≫ a := by
  intro V U r X f K j i F P w a top
  have hr : SSet.quasicategoryIsofibrations r :=
    SSet.quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _)
      (SSet.quasicategoryIsofibrations_terminal_from SSet.coherentIso)
  have hf : IsReedyFibration f := coherentNerve_isReedyFibration_of_quasicategoryIsofibrations hr
  have hP : reedyGeneratingTrivialCofibrations P.ι :=
    MorphismProperty.ofHoms.mk (⟨1, 0, 0⟩ : ℕ × (m : ℕ) × Fin (m + 2))
  let h : HasLiftingProperty P.ι f :=
    (isReedyFibration_iff_reedyGeneratingTrivialCofibrations_rlp f).1 hf _ hP
  have ha : P.ι ≫ a = top := by
    apply P.hom_ext
    · rw [P.inl_ι_assoc]
      exact (P.isPushout.inl_desc _ _ _).symm
    · rw [P.inr_ι_assoc]
      exact (P.isPushout.inr_desc _ _ _).symm
  let s : CommSq top P.ι f (a ≫ f) := ⟨by rw [← ha, Category.assoc]⟩
  let : s.HasLift := h.sq_hasLift s
  refine ⟨s.lift, s.fac_left, s.fac_right, ?_, ?_⟩
  · rw [s.fac_left]
    exact P.isPushout.inl_desc _ _ _
  · rw [s.fac_left]
    exact P.isPushout.inr_desc _ _ _

end LeanFormalizations.CompleteSegalSpaces
