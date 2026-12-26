module

public import LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
import all LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Strict relative extension families

The fixed-object-function mapping space represents actual enriched functors into
powered targets. For a prescribed source restriction and a prescribed target
functor, take the pullback over these two original constant families. Its points
at every simplicial parameter are the actual strict relative extensions with
both prescribed triangles. This is the relative lift-space construction used
in the corrected approach to HTT A.3.2.24, printed pp. 867–868.
-/

public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace

open RightMappingComparison
attribute [local instance] enrichedFunctorCategory
noncomputable section

variable {A B C D : SCat.{u}}

/-- Postcomposition on the powered target uses the actual internal-hom map of
 each original enriched Hom map; its objects are the original target images. -/
@[expose] def powerMap (K : SSet.{u}) (p : EnrichedFunctor SSet.{u} C D) :
    EnrichedFunctor SSet.{u} (power K C) (power K D) where
  obj x := p.obj x
  map x y := (ihom K).map (p.map x y)
  map_id x := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    apply Functor.functorHom_ext
    intro d q
    apply ConcreteCategory.hom_ext
    intro k
    exact ConcreteCategory.congr_hom (congr_app (p.map_id x) d) PUnit.unit
  map_comp x y z := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    apply Functor.functorHom_ext
    intro d q
    apply ConcreteCategory.hom_ext
    intro k
    let x' : C := x
    let y' : C := y
    let z' : C := z
    let args : ((x' ⟶[SSet] y') ⊗ (y' ⟶[SSet] z')).obj d := (atParam a q k, atParam b q k)
    exact ConcreteCategory.congr_hom (congr_app (p.map_comp x' y' z') d) args

set_option backward.isDefEq.respectTransparency false in
/-- A family represented after restricting the source is the original
classified enriched functor precomposed by the given enriched map. -/
theorem represent_pre {φ : B → C} {K : SSet.{u}} (j : EnrichedFunctor SSet.{u} A B)
    (f : K ⟶ space φ) :
    (represent (φ ∘ j.obj) K (f ≫ pre φ j)).val = j.comp SSet (represent φ K f).val := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) ?_
  intro x y
  change _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro b
  apply Functor.functorHom_ext
  intro d q
  apply ConcreteCategory.hom_ext
  intro k
  change ((f.app d k).hom (j.obj x) (j.obj y)).app d (𝟙 d)
    ((j.map x y).app d ((x ⟶[SSet] y).map q b)) =
    ((f.app d k).hom (j.obj x) (j.obj y)).app d (𝟙 d)
      (((j.obj x) ⟶[SSet] (j.obj y)).map q ((j.map x y).app n b))
  rw [(j.map x y).naturality_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Target postcomposition of a represented family uses the actual map between
powered targets. -/
theorem represent_post {φ : B → C} {K : SSet.{u}} (p : EnrichedFunctor SSet.{u} C D)
    (f : K ⟶ space φ) :
    (represent (p.obj ∘ φ) K (f ≫ post φ p)).val = (represent φ K f).val.comp SSet (powerMap K p) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) ?_
  intro x y
  change _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro b
  apply Functor.functorHom_ext
  intro d q
  apply ConcreteCategory.hom_ext
  intro k
  rfl

/-- Regard an actual enriched functor as a family independent of the parameter. -/
@[expose] def constantFamily {φ : A → C} (K : SSet.{u}) (a : EnrichedFunctor SSet.{u} A C)
    (ha : a.obj = φ) : Family φ K := by
  subst φ
  exact {
    hom := fun x y ↦ Functor.HomObj.ofNatTrans (a.map x y)
    unit := fun x d _ ↦ ConcreteCategory.congr_hom (congr_app (a.map_id x) d) PUnit.unit
    comp := fun x y z d _ f g ↦ by
      change (a.map x z).app d ((eComp SSet x y z).app d (f, g)) =
        (eComp SSet (a.obj x) (a.obj y) (a.obj z)).app d
          ((a.map x y).app d f, (a.map y z).app d g)
      exact ConcreteCategory.congr_hom (congr_app (a.map_comp x y z) d)
        (show ((x ⟶[SSet] y) ⊗ (y ⟶[SSet] z)).obj d from (f, g)) }

/-- The original constant family as a map into the fixed-function mapping space. -/
@[expose] def constantMap {φ : A → C} (K : SSet.{u}) (a : EnrichedFunctor SSet.{u} A C)
    (ha : a.obj = φ) : K ⟶ space φ :=
  (familyEquiv φ K).symm (constantFamily K a ha)

/-- Restricting the source of a constant family gives the constant family
of the actual composite enriched functor. -/
theorem constantMap_pre {φ : B → C} (K : SSet.{u}) (a : EnrichedFunctor SSet.{u} B C)
    (ha : a.obj = φ) (j : EnrichedFunctor SSet.{u} A B) :
    constantMap K a ha ≫ pre φ j = constantMap K (j.comp SSet a) (congrArg (· ∘ j.obj) ha) := by
  subst φ
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro k
  apply Family.ext
  funext x y
  rfl

/-- Postcomposing a constant family gives the constant family of the actual
composite enriched functor. -/
theorem constantMap_post {φ : A → C} (K : SSet.{u}) (a : EnrichedFunctor SSet.{u} A C)
    (ha : a.obj = φ) (p : EnrichedFunctor SSet.{u} C D) :
    constantMap K a ha ≫ post φ p = constantMap K (a.comp SSet p) (congrArg (p.obj ∘ ·) ha) := by
  subst φ
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro k
  apply Family.ext
  funext x y
  rfl

/-- The functor from the original enriched category to its power which regards
 each original Hom map as constant in the parameter. -/
@[expose] def constantPower (K : SSet.{u}) (C : SCat.{u}) :
    EnrichedFunctor SSet.{u} C (power K C) :=
  (represent (id : C → C) K (constantMap K (EnrichedFunctor.id SSet C) rfl)).val

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along any simplicial parameter map preserves constant families. -/
theorem constantMap_natural {φ : A → C} {K L : SSet.{u}} (i : K ⟶ L)
    (a : EnrichedFunctor SSet.{u} A C) (ha : a.obj = φ) :
    i ≫ constantMap L a ha = constantMap K a ha := by
  subst φ
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro k
  apply Family.ext
  funext x y
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The constant family of a functor classifies its actual constant-powered functor. -/
theorem represent_constantMap {φ : A → C} (K : SSet.{u}) (a : EnrichedFunctor SSet.{u} A C)
    (ha : a.obj = φ) : (represent φ K (constantMap K a ha)).val = a.comp SSet (constantPower K C) := by
  subst φ
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) ?_
  intro x y
  change _ ≫ 𝟙 _ = _
  rw [Category.comp_id]
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro b
  apply Functor.functorHom_ext
  intro d q
  apply ConcreteCategory.hom_ext
  intro k
  change (a.map x y).app d ((x ⟶[SSet] y).map q b) =
    ((a.obj x) ⟶[SSet] (a.obj y)).map q ((a.map x y).app n b)
  exact (a.map x y).naturality_apply q b

set_option backward.isDefEq.respectTransparency false in
/-- Restriction in the parameter and postcomposition of the target commute on
 the actual enriched powers. -/
theorem powerMap_restrictPower {K L : SSet.{u}} (i : K ⟶ L) (p : EnrichedFunctor SSet.{u} C D) :
    (powerMap L p).comp SSet (restrictPower i D) =
      (restrictPower i C).comp SSet (powerMap K p) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) ?_
  intro x y
  change ((ihom L).map (p.map x y) ≫ (MonoidalClosed.pre i).app _) ≫ 𝟙 _ =
    (MonoidalClosed.pre i).app _ ≫ (ihom K).map (p.map x y)
  rw [Category.comp_id]
  exact ((MonoidalClosed.pre i).naturality (p.map x y)).symm

/-- The actual constant-power functor restricts to the constant-power functor
with the new parameter. -/
theorem constantPower_restrictPower {K L : SSet.{u}} (i : K ⟶ L) (C : SCat.{u}) :
    (constantPower L C).comp SSet (restrictPower i C) = constantPower K C := by
  have h := represent_natural (id : C → C) i (constantMap L (EnrichedFunctor.id SSet C) rfl)
  refine h.symm.trans ?_
  exact congrArg (fun f ↦ (represent (id : C → C) K f).val)
    (constantMap_natural i (EnrichedFunctor.id SSet C) rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition of actual constant-powered functors agrees with the
constant power of the original enriched target map. -/
theorem constantPower_powerMap (K : SSet.{u}) (p : EnrichedFunctor SSet.{u} C D) :
    (constantPower K C).comp SSet (powerMap K p) = p.comp SSet (constantPower K D) := by
  have h := represent_post p (constantMap K (EnrichedFunctor.id SSet C) rfl)
  refine h.symm.trans ?_
  refine congrArg (fun f ↦ (represent (p.obj ∘ id) K f).val)
    (constantMap_post K (EnrichedFunctor.id SSet C) rfl p) |>.trans ?_
  change (represent p.obj K (constantMap K ((EnrichedFunctor.id SSet C).comp SSet p) rfl)).val = _
  have he : (EnrichedFunctor.id SSet C).comp SSet p = p := by
    refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) ?_
    intro x y
    change (𝟙 _ ≫ p.map x y) ≫ 𝟙 _ = _
    simp
  rw [represent_constantMap, he]

/-- The strictly specified source restriction and target functor of an enriched
relative extension problem, with the specified function on original objects. -/
structure RelativeBoundary (j : EnrichedFunctor SSet.{u} A B) (p : EnrichedFunctor SSet.{u} C D)
    (φ : B → C) where
  old : EnrichedFunctor SSet.{u} A C
  lower : EnrichedFunctor SSet.{u} B D
  old_obj : old.obj = φ ∘ j.obj
  lower_obj : lower.obj = p.obj ∘ φ

variable {j : EnrichedFunctor SSet.{u} A B} {p : EnrichedFunctor SSet.{u} C D}
variable {φ : B → C}

/-- The actual pair of source restriction and target postcomposition on the
fixed-object-function mapping space. -/
@[expose] def restrictionPair (j : EnrichedFunctor SSet.{u} A B) (p : EnrichedFunctor SSet.{u} C D) (φ : B → C) :
    space φ ⟶ space (φ ∘ j.obj) ⊗ space (p.obj ∘ φ) := lift (pre φ j) (post φ p)

/-- The two prescribed constant families in the actual product of mapping spaces. -/
@[expose] def boundaryPoint (b : RelativeBoundary j p φ) :
    𝟙_ SSet.{u} ⟶ space (φ ∘ j.obj) ⊗ space (p.obj ∘ φ) :=
  lift (constantMap _ b.old b.old_obj) (constantMap _ b.lower b.lower_obj)

/-- The strict fibre of the original pair of mapping-space maps over these
prescribed functors. -/
abbrev strictExtensionSpace (b : RelativeBoundary j p φ) : SSet.{u} :=
  pullback (restrictionPair j p φ) (boundaryPoint b)

/-- The original projection which forgets the two strict triangle equalities. -/
abbrev strictExtensionForget (b : RelativeBoundary j p φ) : strictExtensionSpace b ⟶ space φ :=
  pullback.fst (restrictionPair j p φ) (boundaryPoint b)

/-- The actual strict extensions with parameter `K`: the enriched functor into
`power K C` has object action `φ` and satisfies both original triangles with
the prescribed constant families. -/
abbrev StrictFamily (b : RelativeBoundary j p φ) (K : SSet.{u}) :=
  { F : Fixed φ K // j.comp SSet F.val = b.old.comp SSet (constantPower K C) ∧
    F.val.comp SSet (powerMap K p) = b.lower.comp SSet (constantPower K D) }

set_option backward.isDefEq.respectTransparency false in
private theorem strictExtension_old {K : SSet.{u}} (b : RelativeBoundary j p φ) (f : K ⟶ strictExtensionSpace b) :
    (f ≫ strictExtensionForget b) ≫ pre φ j = constantMap K b.old b.old_obj := by
  let q := restrictionPair j p φ
  let t := boundaryPoint b
  have w : f ≫ pullback.fst q t ≫ q = f ≫ pullback.snd q t ≫ t := by rw [pullback.condition]
  have h := congrArg (· ≫ fst (space (φ ∘ j.obj)) (space (p.obj ∘ φ))) w
  simp only [Category.assoc, q, t, restrictionPair, boundaryPoint, lift_fst] at h
  have hu : f ≫ pullback.snd q t = toUnit K := toUnit_unique _ _
  change (f ≫ pullback.fst q t) ≫ pre φ j = f ≫ pullback.snd q t ≫ constantMap _ b.old b.old_obj at h
  exact h.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ constantMap _ b.old b.old_obj) hu).trans
    (constantMap_natural (toUnit K) b.old b.old_obj)))

set_option backward.isDefEq.respectTransparency false in
private theorem strictExtension_lower {K : SSet.{u}} (b : RelativeBoundary j p φ) (f : K ⟶ strictExtensionSpace b) :
    (f ≫ strictExtensionForget b) ≫ post φ p = constantMap K b.lower b.lower_obj := by
  let q := restrictionPair j p φ
  let t := boundaryPoint b
  have w : f ≫ pullback.fst q t ≫ q = f ≫ pullback.snd q t ≫ t := by rw [pullback.condition]
  have h := congrArg (· ≫ snd (space (φ ∘ j.obj)) (space (p.obj ∘ φ))) w
  simp only [Category.assoc, q, t, restrictionPair, boundaryPoint, lift_snd] at h
  have hu : f ≫ pullback.snd q t = toUnit K := toUnit_unique _ _
  change (f ≫ pullback.fst q t) ≫ post φ p = f ≫ pullback.snd q t ≫ constantMap _ b.lower b.lower_obj at h
  exact h.trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ constantMap _ b.lower b.lower_obj) hu).trans
    (constantMap_natural (toUnit K) b.lower b.lower_obj)))

set_option backward.isDefEq.respectTransparency false in
private def strictExtensionLift {K : SSet.{u}} (b : RelativeBoundary j p φ) (F : StrictFamily b K) :
    K ⟶ strictExtensionSpace b := by
  let m := (represent φ K).symm F.val
  have h := (represent φ K).apply_symm_apply F.val
  have ho : m ≫ pre φ j = constantMap K b.old b.old_obj := by
    apply (represent (φ ∘ j.obj) K).injective
    apply Subtype.ext
    rw [represent_pre, h, represent_constantMap]
    exact F.property.1
  have ht : m ≫ post φ p = constantMap K b.lower b.lower_obj := by
    apply (represent (p.obj ∘ φ) K).injective
    apply Subtype.ext
    rw [represent_post, h, represent_constantMap]
    exact F.property.2
  refine pullback.lift m (toUnit K) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, restrictionPair, boundaryPoint, lift_fst]
    exact ho.trans (constantMap_natural (toUnit K) b.old b.old_obj).symm
  · simp only [Category.assoc, restrictionPair, boundaryPoint, lift_snd]
    exact ht.trans (constantMap_natural (toUnit K) b.lower b.lower_obj).symm

set_option backward.isDefEq.respectTransparency false in
/-- Maps from any simplicial parameter into the strict relative extension space
classify exactly the powered-target enriched functors with both prescribed triangles. -/
def strictExtensionEquiv (b : RelativeBoundary j p φ) (K : SSet.{u}) :
    (K ⟶ strictExtensionSpace b) ≃ StrictFamily b K where
  toFun f := ⟨represent φ K (f ≫ strictExtensionForget b), by
    constructor
    · rw [← represent_pre, strictExtension_old, represent_constantMap]
    · rw [← represent_post, strictExtension_lower, represent_constantMap]⟩
  invFun := strictExtensionLift b
  left_inv f := by
    apply pullback.hom_ext
    · unfold strictExtensionLift
      rw [pullback.lift_fst, Equiv.symm_apply_apply]
    · unfold strictExtensionLift
      rw [pullback.lift_snd]
      exact toUnit_unique _ _
  right_inv F := by
    apply Subtype.ext
    change (represent φ K) (strictExtensionLift b F ≫ strictExtensionForget b) = F.val
    unfold strictExtensionLift
    rw [pullback.lift_fst, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of the relative extension is the actual enriched restriction
between the original powered targets, with both triangles preserved by the
strict extension classification. -/
theorem strictExtensionEquiv_natural (b : RelativeBoundary j p φ) {K L : SSet.{u}}
    (i : K ⟶ L) (f : L ⟶ strictExtensionSpace b) :
    (strictExtensionEquiv b K (i ≫ f)).val.val =
      (strictExtensionEquiv b L f).val.val.comp SSet (restrictPower i C) := by
  change (represent φ K ((i ≫ f) ≫ strictExtensionForget b)).val =
    (represent φ L (f ≫ strictExtensionForget b)).val.comp SSet (restrictPower i C)
  rw [Category.assoc, represent_natural]

/-- The underlying map of a classified strict extension is the original map
from the fixed-function representer, with its two specified conditions. -/
theorem strictExtensionEquiv_forget (b : RelativeBoundary j p φ) (K : SSet.{u}) (f : K ⟶ strictExtensionSpace b) :
    (strictExtensionEquiv b K f).val = represent φ K (f ≫ strictExtensionForget b) := by
  unfold strictExtensionEquiv
  rfl

end
end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
