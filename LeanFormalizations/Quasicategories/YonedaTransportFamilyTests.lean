module

import LeanFormalizations.Quasicategories.YonedaTransportFamily
import LeanFormalizations.Quasicategories.CoherentCylinder

/-! Regression on the actual undercategory of the walking arrow, with a coefficient
map acting differently at its two ends. -/

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.YonedaTransport.Regression

open SSet

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev J := coherentIso.{0}
private abbrev E := I ⊗ J
private abbrev p := fst I J
private abbrev x := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev y := stdSimplex.obj₀Equiv.symm (1 : Fin 2)
private abbrev A := fiber p x
private abbrev S := sectionSpace p (target x)

private theorem hp : leftFibrations p := by
  rintro _ _ _ ⟨i, _⟩
  exact coherentIso.rlp_cylinder_fst I _ inferInstance

-- The identity arrow and the walking nonidentity arrow both have source 0.
private def arrow : shape x _⦋0⦌ :=
  (joinExtensionsSimplexEquiv (SSet.const x : (Δ[0] : SSet.{0}) ⟶ I) ⦋0⦌).symm
    ⟨(simplicialJoinStdIso 0 0).hom, by
      rw [simplicialJoinStdIso_zero_zero_inl, stdSimplex.δ_one_eq_const]⟩

private theorem arrow_end : (target x).app (op ⦋0⦌) arrow = y := by
  change SSet.yonedaEquiv (simplicialJoinInr Δ[0] Δ[0] ≫
    (simplicialJoinStdIso 0 0).hom) = y
  rw [simplicialJoinStdIso_zero_zero_inr, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]

example : arrow ≠ pointUndercategoryIdentity x := by
  intro h
  have he := arrow_end
  rw [h, target, joinExtensionsProjection_app_identity] at he
  exact Fin.zero_ne_one (congrArg stdSimplex.obj₀Equiv he)

-- Use the whole coherent interval of labels as the input family.
private def a : J ⟶ A := pullback.lift
  (lift (SSet.const x) (𝟙 J)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (by
    rw [SSet.comp_const]
    exact CartesianMonoidalCategory.lift_fst _ _)

private abbrev value := pullback.fst p (SSet.const x : (Δ[0] : SSet.{0}) ⟶ I)
private abbrev label := value ≫ snd I J

example : a ≫ label = 𝟙 J := by
  rw [label, ← Category.assoc, a, value, pullback.lift_fst, CartesianMonoidalCategory.lift_snd]

-- Lift the universal family by keeping its coefficient constant.
private def center : A ⟶ sectionSpace p (prism x) :=
  (sectionSpaceHomEquiv p (prism x) A).symm
    ⟨lift (fst _ A ≫ prism x) (snd _ A ≫ label), CartesianMonoidalCategory.lift_fst _ _⟩

private theorem normalized : center ≫ restrict p x = input p x := by
  apply (sectionSpaceHomEquiv p _ _).injective
  apply Subtype.ext
  rw [restrict, sectionSpaceHomEquiv_comp_restriction, center, input,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change ((boundary x).ι ▷ A) ≫ lift (fst _ A ≫ prism x) (snd _ A ≫ label) =
    snd (boundary x).pt A ≫ value
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, CartesianMonoidalCategory.lift_fst,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc, onBoundary,
      value, show pullback.fst p (SSet.const x : (Δ[0] : SSet.{0}) ⟶ I) ≫ fst I J = _ from
        pullback.condition (f := p) (g := (SSet.const x : (Δ[0] : SSet.{0}) ⟶ I)),
      SSet.comp_const, SSet.comp_const, SSet.comp_const]
  · rw [Category.assoc, CartesianMonoidalCategory.lift_snd,
      CartesianMonoidalCategory.whiskerRight_snd_assoc, Category.assoc]

private abbrev u := center ≫ project p x

private theorem endpoint_family :
    (sectionSpaceHomEquiv p (target x) A u).val ≫ snd I J = snd _ A ≫ label := by
  have h := (project_family p x (𝟙 _) center
    (normalized.trans (Category.id_comp _).symm)).2.2
  change (sectionSpaceHomEquiv p (target x) A u).val = _ at h
  rw [h, center, Equiv.apply_symm_apply, Category.assoc, CartesianMonoidalCategory.lift_snd,
    CartesianMonoidalCategory.whiskerRight_snd_assoc]

-- At 0 discard the label. At 1 retain it. This is a strict coefficient map over the base.
private def act : E ⟶ J :=
  (coherentIso.homEquivVertices _).symm fun z ↦
    if stdSimplex.obj₀Equiv z.1 = 0 then WalkingIso.zero else z.2.obj 0

private def f : E ⟶ E := lift p act
private theorem hf : f ≫ p = p := CartesianMonoidalCategory.lift_fst _ _
private abbrev b := vertexFiberMap p p f hf (SSet.const x)
private abbrev n := sectionSpacePostcompose p p f hf (target x)

private theorem act_source : b ≫ label = SSet.const coherentIso.x₀ := by
  rw [label, ← Category.assoc, b, vertexFiberMap, value, pullback.lift_fst,
    Category.assoc, f, CartesianMonoidalCategory.lift_snd]
  apply (coherentIso.homEquivVertices _).injective
  funext z
  rw [coherentIso.homEquivVertices_comp_apply, act]
  erw [Equiv.apply_symm_apply]
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := p) (g := (SSet.const x : (Δ[0] : SSet.{0}) ⟶ I))) (op ⦋0⦌)) z
  have hz : stdSimplex.obj₀Equiv ((value.app _ z).1) = 0 := by
    rw [show (value.app _ z).1 = x from h]
    exact stdSimplex.obj₀Equiv.apply_symm_apply _
  rw [ite_eq_left hz]
  rfl

private def readAtArrow (w : A ⟶ S) : J ⟶ J :=
  lift (SSet.const arrow) a ≫ (sectionSpaceHomEquiv p (target x) A w).val ≫ snd I J

private theorem before : readAtArrow (b ≫ u) = SSet.const coherentIso.x₀ := by
  rw [readAtArrow, sectionSpaceHomEquiv_comp_parameter, Category.assoc, endpoint_family,
    CartesianMonoidalCategory.whiskerLeft_snd_assoc, act_source, SSet.comp_const,
    SSet.comp_const]

private theorem after : readAtArrow (u ≫ n) = 𝟙 J := by
  rw [readAtArrow, n, sectionSpaceHomEquiv_comp_postcompose, Category.assoc, f,
    CartesianMonoidalCategory.lift_snd]
  apply (coherentIso.homEquivVertices _).injective
  funext z
  rw [coherentIso.homEquivVertices_comp_apply, coherentIso.homEquivVertices_comp_apply,
    act]
  erw [Equiv.apply_symm_apply]
  let r := lift (SSet.const arrow) a ≫ (sectionSpaceHomEquiv p (target x) A u).val
  have h₀ : r ≫ p = SSet.const y := by
    unfold r
    rw [Category.assoc, (sectionSpaceHomEquiv p (target x) A u).property,
      ← Category.assoc, CartesianMonoidalCategory.lift_fst, SSet.const_comp, arrow_end]
  have h₁ : r ≫ snd I J = 𝟙 J := by
    unfold r
    rw [Category.assoc, endpoint_family, ← Category.assoc,
      CartesianMonoidalCategory.lift_snd]
    rw [label, ← Category.assoc, a, value, pullback.lift_fst, CartesianMonoidalCategory.lift_snd]
  have hx : (r.app _ z).1 = y :=
    by
      have eq := ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋0⦌)) z
      exact eq
  have hy : (r.app _ z).2 = z :=
    by
      have eq := ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) z
      exact eq
  change (if stdSimplex.obj₀Equiv (r.app _ z).1 = 0 then WalkingIso.zero
    else (r.app _ z).2.obj 0) = z.obj 0
  rw [hx, hy, y, Equiv.apply_symm_apply]
  rfl

-- At the identity the comparison is fixed. At the nondegenerate arrow
-- it connects the constant source action to a genuinely varying map of labels.
example : ∃ K : A ⊗ J ⟶ S,
    K ≫ pointUndercategorySectionEvaluation p x = fst A J ≫ b ∧
    readAtArrow (lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ K) = SSet.const coherentIso.x₀ ∧
    readAtArrow (lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ K) = 𝟙 J ∧
    lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ K ≠
      lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ K := by
  obtain ⟨d⟩ := exists_contraction p x hp center normalized
  obtain ⟨_, _, _, h₀, h₁, h⟩ := naturality p p x f hf center normalized center d
  let K := (applied p p x f hf center normalized ▷ J) ≫ d.hom ≫ project p x
  have h₀' : lift (𝟙 A) (SSet.const coherentIso.x₀) ≫ K = b ≫ u := by
    unfold K
    rw [← Category.assoc (applied _ _ _ _ _ _ _ ▷ J)]
    exact h₀
  have h₁' : lift (𝟙 A) (SSet.const coherentIso.x₁) ≫ K = u ≫ n := by
    unfold K
    rw [← Category.assoc (applied _ _ _ _ _ _ _ ▷ J)]
    exact h₁
  refine ⟨K, ?_, by rw [h₀', before], by rw [h₁', after], ?_⟩
  · unfold K
    rw [← Category.assoc]
    exact h
  · rw [h₀', h₁']
    intro eq
    have he := before.symm.trans ((congrArg readAtArrow eq).trans after)
    have bad := ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋0⦌)) coherentIso.x₁
    exact Bool.false_ne_true (congrArg (fun z : J _⦋0⦌ ↦ WalkingIso.equivBool (z.obj 0)) bad)

#print axioms prism_identity
#print axioms exists_center
#print axioms project_family
#print axioms project_section
#print axioms exists_contraction
#print axioms naturality
#print axioms exists_inverse_square

end

end LeanFormalizations.Quasicategories.YonedaTransport.Regression
