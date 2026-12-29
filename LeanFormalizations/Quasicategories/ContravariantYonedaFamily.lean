module

public import LeanFormalizations.Quasicategories.SimplicialDependentProduct
public import LeanFormalizations.Quasicategories.SimplicialMappingPathComparison
public import LeanFormalizations.Quasicategories.RightFibrationRelativeLift
import LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.Quasicategories.SubcomplexRangePushout

/-!
# Contravariant Yoneda evaluation over the representing point

[Rzk §9, contravariant naturality](https://github.com/higher-category-formalization/rzk-shott/blob/76c5b0cbd3e708e7d65eddeaaaee31a09c0332ae/src/simplicial-hott/09-yoneda.rzk.md#L769-L779) identifies the need to
prove contravariance as the representing point varies. Here the analytic
family is the dependent product of the source pullback along the target
of the actual arrow object. Identity evaluation is the counit restricted
to the constant arrows, over the original simplicial base.

The contraction uses the maximum on the walking arrow. It preserves the
target, starts at the given arrow and ends at the identity of its target.
The contraction preserves the union of the arrows over the smaller
parameter and the identities over the larger one. The union inclusion
is right anodyne, so the right fibration supplies the extension of the
given map on the union. Adjunction transposes this into a lift for
identity evaluation against every monomorphism.

A single relative cylinder lift gives the inverse section through
contravariant transport. The coherent comparison with the identity is
over the coefficient family. The construction concerns actual simplicial
slices. A comparison with a join model or a literal Rzk interpretation
has its own required data.

Mathlib uses Apache-2.0. See `LICENSES/Mathlib-Apache-2.0.txt`.
* [Standard simplices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean)
  by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright 2021 Kim Morrison).
* [Cylinders](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L175-L207)
  by Joël Riou and Jack McKoen (copyright 2024 Joël Riou).
* [Cartesian products](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean)
  by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier (copyright 2019 Kim Morrison and Adam Topaz).
* [Currying](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L151-L194)
  by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou (copyright 2020 Kim Morrison).
* [Slice pullback](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Over/Pullback.lean#L58-L81)
  by Bhavik Mehta and Andrew Yang (copyright 2021 Bhavik Mehta).
* [Pushout descent](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L243-L265)
  by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison).
* [Adjunction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Adjunction/Basic.lean#L175-L230)
  by Reid Barton, Johan Commelin and Bhavik Mehta (copyright 2019 Reid Barton).

The maximum on simplices uses the same pointwise construction as
`RelativeCellPullbackTests` in Shared Lean.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift comp_lift lift_fst lift_snd)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.ContravariantYonedaFamily

open SimplicialMappingPath (constantPath constantPath_endpoint constantPath_endpoint_assoc paths)

noncomputable section

local notation "I" => Δ[1]

private def intervalMax : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}) where
  app _ := ↾fun z ↦ stdSimplex.objMk
    ⟨fun j ↦ max ((stdSimplex.objEquiv z.1).toOrderHom j)
      ((stdSimplex.objEquiv z.2).toOrderHom j), fun _ _ e ↦
      max_le_max (stdSimplex.monotone_apply _ e) (stdSimplex.monotone_apply _ e)⟩
  naturality _ _ _ := rfl

private theorem max_zero {X : SSet.{u}} (g : X ⟶ I) :
    lift g (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ intervalMax = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro j
  change max ((stdSimplex.objEquiv (g.app d x)).toOrderHom j) (0 : Fin 2) = _
  exact max_eq_left (Fin.zero_le _)

private theorem max_one {X : SSet.{u}} (g : X ⟶ I) :
    lift g (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ intervalMax =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro j
  change max ((stdSimplex.objEquiv (g.app d x)).toOrderHom j) (1 : Fin 2) = 1
  exact max_eq_right (Fin.le_last _)

private theorem one_max {X : SSet.{u}} (g : X ⟶ I) :
    lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) g ≫ intervalMax =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro j
  change max (1 : Fin 2) ((stdSimplex.objEquiv (g.app d x)).toOrderHom j) = 1
  exact max_eq_left (Fin.le_last _)

private def advance {X B : SSet.{u}} (r : X ⟶ I) (f : X ⟶ paths B) : X ⟶ paths B :=
  curry (lift (lift (fst I X) (snd I X ≫ r) ≫ intervalMax) (snd I X ≫ f) ≫
    (ihom.ev I).app B)

private theorem advance_natural {X Y B : SSet.{u}} (r : X ⟶ I) (f : X ⟶ paths B)
    (g : Y ⟶ X) : g ≫ advance r f = advance (g ≫ r) (g ≫ f) := by
  rw [advance, ← curry_natural_left, advance]
  simp only [← Category.assoc, comp_lift, CartesianMonoidalCategory.whiskerLeft_fst,
    CartesianMonoidalCategory.whiskerLeft_snd]

private theorem advance_zero {X B : SSet.{u}} (f : X ⟶ paths B) :
    advance (SSet.const (stdSimplex.obj₀Equiv.symm 0)) f = f := by
  apply uncurry_injective
  rw [advance, uncurry_curry, uncurry_eq, SSet.comp_const, max_zero]
  congr 1

private theorem advance_one {X B : SSet.{u}} (f : X ⟶ paths B) :
    advance (SSet.const (stdSimplex.obj₀Equiv.symm 1)) f =
      f ≫ arrowEndpoint B 1 ≫ constantPath B := by
  apply uncurry_injective
  rw [advance, uncurry_curry, SSet.comp_const, max_one, constantPath, ← Category.assoc,
    ← curry_natural_left, uncurry_curry, CartesianMonoidalCategory.whiskerLeft_snd,
    arrowEndpoint, ← Category.assoc (snd I X) f,
    ← Category.assoc (snd I X ≫ f), leftCylinderEndpoint, comp_lift,
    SSet.comp_const, Category.comp_id]

private theorem advance_target {X B : SSet.{u}} (r : X ⟶ I) (f : X ⟶ paths B) :
    advance r f ≫ arrowEndpoint B 1 = f ≫ arrowEndpoint B 1 := by
  rw [advance, curry_arrowEndpoint, ← Category.assoc, comp_lift, ← Category.assoc _ _ intervalMax]
  simp only [comp_lift, leftCylinderEndpoint, lift_fst, one_max, arrowEndpoint]
  rw [← Category.assoc (lift _ (𝟙 X)), lift_snd, Category.id_comp,
    ← Category.assoc f, comp_lift, SSet.comp_const, Category.comp_id]

private theorem advance_constant {X B : SSet.{u}} (r : X ⟶ I) (g : X ⟶ B) :
    advance r (g ≫ constantPath B) = g ≫ constantPath B := by
  have he : I ◁ constantPath B ≫ (ihom.ev I).app B = snd I B := by
    rw [← uncurry_eq, constantPath, uncurry_curry]
  have hc : uncurry (g ≫ constantPath B) = snd I X ≫ g := by
    rw [uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc, he]
    exact CartesianMonoidalCategory.whiskerLeft_snd _ _
  apply uncurry_injective
  rw [advance, uncurry_curry, hc, ← Category.assoc (snd I X) g,
    ← CartesianMonoidalCategory.lift_whiskerLeft,
    Category.assoc, he, lift_snd]

/-- Precompose at time h with the maximum of the original and time coordinates. -/
def contraction (B : SSet.{u}) : paths B ⊗ I ⟶ paths B :=
  advance (snd (paths B) I) (fst (paths B) I)

@[simp, reassoc]
theorem contraction_zero (B : SSet.{u}) : SSet.ι₀ ≫ contraction B = 𝟙 _ := by
  rw [contraction, advance_natural, SSet.ι₀_snd, SSet.ι₀_fst, advance_zero]

@[simp, reassoc]
theorem contraction_one (B : SSet.{u}) :
    SSet.ι₁ ≫ contraction B = arrowEndpoint B 1 ≫ constantPath B := by
  rw [contraction, advance_natural, SSet.ι₁_snd, SSet.ι₁_fst, advance_one, Category.id_comp]

@[simp, reassoc]
theorem contraction_target (B : SSet.{u}) :
    contraction B ≫ arrowEndpoint B 1 = fst _ I ≫ arrowEndpoint B 1 :=
  advance_target _ _

@[simp, reassoc]
theorem contraction_constant (B : SSet.{u}) :
    constantPath B ▷ I ≫ contraction B = fst B I ≫ constantPath B := by
  rw [contraction, advance_natural, CartesianMonoidalCategory.whiskerRight_snd,
    CartesianMonoidalCategory.whiskerRight_fst, advance_constant]

variable {B E U V : SSet.{u}}
local notation "t" => arrowEndpoint B 1
local notation "s" => arrowEndpoint B 0

/-- The copy of the parameter supplied by its constant arrows in the target pullback. -/
def identities (v : V ⟶ B) : V ⟶ pullback v t :=
  pullback.lift (𝟙 V) (v ≫ constantPath B) (by simp)

@[simp, reassoc (attr := simp)]
theorem identities_fst (v : V ⟶ B) : identities v ≫ pullback.fst v t = 𝟙 V :=
  pullback.lift_fst ..

@[simp, reassoc (attr := simp)]
theorem identities_snd (v : V ⟶ B) :
    identities v ≫ pullback.snd v t = v ≫ constantPath B :=
  pullback.lift_snd ..

instance (v : V ⟶ B) : Mono (identities v) := mono_of_mono_fac (identities_fst v)

private abbrev changeParameter (v : V ⟶ B) (j : U ⟶ V) :
    pullback (j ≫ v) t ⟶ pullback v t :=
  ((Over.pullback t).map (Over.homMk (U := Over.mk (j ≫ v)) (V := Over.mk v) j rfl)).left

@[simp, reassoc (attr := simp)]
private theorem changeParameter_fst (v : V ⟶ B) (j : U ⟶ V) :
    changeParameter v j ≫ pullback.fst v t = pullback.fst (j ≫ v) t ≫ j :=
  pullback.lift_fst ..

@[simp, reassoc (attr := simp)]
private theorem changeParameter_snd (v : V ⟶ B) (j : U ⟶ V) :
    changeParameter v j ≫ pullback.snd v t = pullback.snd (j ≫ v) t :=
  pullback.lift_snd ..

private theorem changeParameter_mono (v : V ⟶ B) (j : U ⟶ V) [Mono j] :
    Mono (changeParameter v j) := by
  let : (Over.pullback t).IsRightAdjoint := (Over.mapPullbackAdj t).isRightAdjoint
  dsimp only [changeParameter]
  infer_instance

@[simp, reassoc (attr := simp)]
private theorem identities_changeParameter (v : V ⟶ B) (j : U ⟶ V) :
    identities (j ≫ v) ≫ changeParameter v j = j ≫ identities v := by
  apply pullback.hom_ext <;> simp

/-- The contraction in the actual pullback. The parameter in V stays fixed. -/
def targetCylinder (v : V ⟶ B) : pullback v t ⊗ I ⟶ pullback v t :=
  pullback.lift (fst _ I ≫ pullback.fst v t)
    (pullback.snd v t ▷ I ≫ contraction B) (by
      rw [Category.assoc (pullback.snd v t ▷ I), contraction_target,
        CartesianMonoidalCategory.whiskerRight_fst_assoc]
      exact (Category.assoc _ _ _).trans (congrArg (fst _ I ≫ ·) pullback.condition))

@[simp, reassoc (attr := simp)]
private theorem targetCylinder_fst (v : V ⟶ B) :
    targetCylinder v ≫ pullback.fst v t = fst _ I ≫ pullback.fst v t :=
  pullback.lift_fst ..

@[simp, reassoc (attr := simp)]
theorem targetCylinder_snd (v : V ⟶ B) :
    targetCylinder v ≫ pullback.snd v t = pullback.snd v t ▷ I ≫ contraction B :=
  pullback.lift_snd ..

@[simp, reassoc (attr := simp)]
theorem targetCylinder_zero (v : V ⟶ B) : SSet.ι₀ ≫ targetCylinder v = 𝟙 _ := by
  apply pullback.hom_ext
  · simp
  · simp [SSet.ι₀_comp_assoc, contraction_zero]

@[simp, reassoc (attr := simp)]
theorem targetCylinder_one (v : V ⟶ B) :
    SSet.ι₁ ≫ targetCylinder v = pullback.fst v t ≫ identities v := by
  apply pullback.hom_ext
  · simp
  · simp only [Category.assoc, targetCylinder_snd, SSet.ι₁_comp_assoc, contraction_one,
      identities_snd, pullback.condition_assoc]

@[simp, reassoc (attr := simp)]
theorem targetCylinder_identities (v : V ⟶ B) :
    identities v ▷ I ≫ targetCylinder v = fst V I ≫ identities v := by
  apply pullback.hom_ext
  · simp [CartesianMonoidalCategory.whiskerRight_fst_assoc]
  · rw [Category.assoc, targetCylinder_snd, ← comp_whiskerRight_assoc, identities_snd,
      comp_whiskerRight_assoc, contraction_constant,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc (fst V I), identities_snd]

@[reassoc]
private theorem targetCylinder_changeParameter (v : V ⟶ B) (j : U ⟶ V) :
    changeParameter v j ▷ I ≫ targetCylinder v =
      targetCylinder (j ≫ v) ≫ changeParameter v j := by
  apply pullback.hom_ext
  · simp [CartesianMonoidalCategory.whiskerRight_fst_assoc]
  · simp [← comp_whiskerRight_assoc]

private theorem union_overlap (v : V ⟶ B) (j : U ⟶ V) :
    Subcomplex.range (changeParameter v j) ⊓ Subcomplex.range (identities v) =
      Subcomplex.range (identities (j ≫ v) ≫ changeParameter v j) := by
  ext d x
  change ((∃ a, (changeParameter v j).app d a = x) ∧ (∃ b, (identities v).app d b = x)) ↔
    ∃ u, (identities (j ≫ v) ≫ changeParameter v j).app d u = x
  constructor
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    let u := (pullback.fst (j ≫ v) t).app d a
    have eq : j.app d u = b := calc
      _ = (changeParameter v j ≫ pullback.fst v t).app d a := by rw [changeParameter_fst]; rfl
      _ = (pullback.fst v t).app d x := by
        change (pullback.fst v t).app d ((changeParameter v j).app d a) = _
        rw [ha]
      _ = (identities v ≫ pullback.fst v t).app d b := by
        change _ = (pullback.fst v t).app d ((identities v).app d b)
        rw [hb]
      _ = b := by rw [identities_fst]; rfl
    refine ⟨u, ?_⟩
    rw [identities_changeParameter]
    change (identities v).app d (j.app d u) = x
    rw [eq, hb]
  · rintro ⟨u, hu⟩
    refine ⟨⟨(identities (j ≫ v)).app d u, hu⟩, ⟨j.app d u, ?_⟩⟩
    rw [identities_changeParameter] at hu
    exact hu

private theorem union_stable (v : V ⟶ B) (j : U ⟶ V) :
    let D := Subcomplex.range (changeParameter v j) ⊔ Subcomplex.range (identities v)
    Subcomplex.range (D.ι ▷ I ≫ targetCylinder v) ≤ D := by
  let D := Subcomplex.range (changeParameter v j) ⊔ Subcomplex.range (identities v)
  change Subcomplex.range (D.ι ▷ I ≫ targetCylinder v) ≤ D
  intro d x hx
  change ∃ z, (D.ι ▷ I ≫ targetCylinder v).app d z = x at hx
  obtain ⟨⟨z, h⟩, rfl⟩ := hx
  have hz := z.property
  change (∃ a, (changeParameter v j).app d a = z.val) ∨
    (∃ b, (identities v).app d b = z.val) at hz
  change (∃ a, (changeParameter v j).app d a = (targetCylinder v).app d (z.val, h)) ∨
    (∃ b, (identities v).app d b = (targetCylinder v).app d (z.val, h))
  rcases hz with ⟨a, ha⟩ | ⟨b, hb⟩
  · left
    refine ⟨(targetCylinder (j ≫ v)).app d (a, h), ?_⟩
    have eq := congrArg
      (fun f : pullback (j ≫ v) t ⊗ I ⟶ pullback v t ↦ f.app d ⟨a, h⟩)
      (targetCylinder_changeParameter v j)
    change (targetCylinder v).app d ((changeParameter v j).app d a, h) =
      (changeParameter v j).app d ((targetCylinder (j ≫ v)).app d (a, h)) at eq
    rw [← eq, ha]
  · right
    refine ⟨b, ?_⟩
    have eq := congrArg (fun f : V ⊗ I ⟶ pullback v t ↦ f.app d ⟨b, h⟩)
      (targetCylinder_identities v)
    change (targetCylinder v).app d ((identities v).app d b, h) = (identities v).app d b at eq
    rw [← eq, hb]

private theorem extend_over_identities (v : V ⟶ B) (j : U ⟶ V) [Mono j]
    (p : E ⟶ B) (hp : rightFibrations p)
    (a : pullback (j ≫ v) t ⟶ E) (b : V ⟶ E)
    (ha : a ≫ p = pullback.snd (j ≫ v) t ≫ s) (hb : b ≫ p = v)
    (h : identities (j ≫ v) ≫ a = j ≫ b) :
    ∃ c : pullback v t ⟶ E, changeParameter v j ≫ c = a ∧ identities v ≫ c = b ∧
      c ≫ p = pullback.snd v t ≫ s := by
  let m := changeParameter v j
  let k := identities v
  let : Mono m := changeParameter_mono v j
  let D := Subcomplex.range m ⊔ Subcomplex.range k
  let l := D.lift m le_sup_left
  let r := D.lift k le_sup_right
  have w : CommSq (identities (j ≫ v)) j m k := ⟨identities_changeParameter v j⟩
  have po : IsPushout (identities (j ≫ v)) j l r :=
    Subcomplex.isPushout_of_range_sup_inf w rfl (union_overlap v j)
  have hD : rightAnodyneExtensions D.ι := by
    let G := D.lift (D.ι ▷ I ≫ targetCylinder v) (union_stable v j)
    refine rightAnodyneExtensions_of_deformation D.ι (pullback.fst v t ≫ r)
      (targetCylinder v) G (targetCylinder_zero v) ?_ rfl
    rw [targetCylinder_one, Category.assoc]
    rfl
  let top := po.desc a b h
  have sq : CommSq top D.ι p (pullback.snd v t ≫ s) := ⟨by
    apply po.hom_ext
    · rw [← Category.assoc, po.inl_desc, ha, ← Category.assoc l]
      change _ = m ≫ pullback.snd v t ≫ s
      rw [changeParameter_snd_assoc]
    · rw [← Category.assoc, po.inr_desc, hb, ← Category.assoc r]
      change v = identities v ≫ pullback.snd v t ≫ s
      simp⟩
  obtain ⟨f⟩ := ((hD _ hp).sq_hasLift sq).exists_lift
  refine ⟨f.l, ?_, ?_, f.fac_right⟩
  · change (l ≫ D.ι) ≫ f.l = a
    rw [Category.assoc, f.fac_left, po.inl_desc]
  · change (r ≫ D.ι) ≫ f.l = b
    rw [Category.assoc, f.fac_left, po.inr_desc]

/-- The family of arrows with prescribed targets, regarded over the source. -/
abbrev diagram (B : SSet.{u}) : Over B ⥤ Over B :=
  Over.pullback (arrowEndpoint B 1) ⋙ Over.map (arrowEndpoint B 0)

/-- In the slice over B, each parameter gives its constant arrows. -/
def identityArrows (B : SSet.{u}) : 𝟭 (Over B) ⟶ diagram B where
  app T := Over.homMk (identities T.hom) (by simp)
  naturality T V f := by
    apply Over.OverMorphism.ext
    let target := arrowEndpoint B 1
    have h : pullback.fst T.hom target ≫ f.left ≫ V.hom =
        pullback.snd T.hom target ≫ target := by rw [Over.w, pullback.condition]
    change f.left ≫ identities V.hom = identities T.hom ≫
      pullback.lift (pullback.fst T.hom target ≫ f.left) (pullback.snd T.hom target)
        ((Category.assoc _ _ _).trans h)
    apply pullback.hom_ext
    · rw [Category.assoc, identities_fst, Category.comp_id, Category.assoc,
        pullback.lift_fst, identities_fst_assoc]
    · rw [Category.assoc, identities_snd, Category.assoc, pullback.lift_snd, identities_snd,
        ← Category.assoc, Over.w]

/-- Its underlying simplicial map is the canonical insertion of identities. -/
@[simp]
theorem identityArrows_app_left (B : SSet.{u}) (T : Over B) :
    ((identityArrows B).app T).left = identities T.hom := by
  change (Over.homMk (U := T) (V := (diagram B).obj T) (identities T.hom) (by simp)).left = _
  exact Over.homMk_left _ _

variable {R : Over (paths B) ⥤ Over B}

/-- The dependent product of the source pullback, right adjoint to the arrow family. -/
def sectionAdjunction (h : Over.pullback (arrowEndpoint B 1) ⊣ R) :
    diagram B ⊣ Over.pullback (arrowEndpoint B 0) ⋙ R :=
  h.comp (Over.mapPullbackAdj (arrowEndpoint B 0))

/-- Evaluate the actual section family at the constant arrow over each target. -/
def evaluation (h : Over.pullback (arrowEndpoint B 1) ⊣ R) (p : Over B) :
    (Over.pullback (arrowEndpoint B 0) ⋙ R).obj p ⟶ p :=
  (identityArrows B).app ((Over.pullback (arrowEndpoint B 0) ⋙ R).obj p) ≫
    (sectionAdjunction h).counit.app p

/-- For every simplicial parameter over B, evaluation restricts the adjoint family itself. -/
theorem evaluation_transpose (adj : Over.pullback (arrowEndpoint B 1) ⊣ R) (p T : Over B) (h : T ⟶ (Over.pullback s ⋙ R).obj p) :
    h ≫ evaluation adj p =
      (identityArrows B).app T ≫ ((sectionAdjunction adj).homEquiv T p).symm h := by
  have hn := (identityArrows B).naturality h
  simp only [Functor.id_map] at hn
  rw [evaluation, ← Category.assoc, hn, Category.assoc, Adjunction.homEquiv_counit]

/-- On underlying simplicial sets the evaluated map is the literal restriction to
the parameter's constant arrows. This equation uses only public declarations. -/
theorem evaluation_transpose_left (adj : Over.pullback (arrowEndpoint B 1) ⊣ R)
    (p T : Over B) (h : T ⟶ (Over.pullback s ⋙ R).obj p) :
    h.left ≫ (evaluation adj p).left =
      identities T.hom ≫ (((sectionAdjunction adj).homEquiv T p).symm h).left := by
  simpa only [Over.comp_left, identityArrows_app_left] using
    congrArg Over.Hom.left (evaluation_transpose adj p T h)

/-- Identity evaluation commutes strictly with a map of coefficients over B. -/
theorem evaluation_natural (adj : Over.pullback (arrowEndpoint B 1) ⊣ R) {p q : Over B} (f : p ⟶ q) :
    (Over.pullback s ⋙ R).map f ≫ evaluation adj q = evaluation adj p ≫ f := by
  have hn := (identityArrows B).naturality ((Over.pullback s ⋙ R).map f)
  simp only [Functor.id_map] at hn
  have he := (sectionAdjunction adj).counit.naturality f
  change (diagram B).map ((Over.pullback s ⋙ R).map f) ≫
    (sectionAdjunction adj).counit.app q = (sectionAdjunction adj).counit.app p ≫ f at he
  rw [evaluation, evaluation, ← Category.assoc, hn,
    Category.assoc, he, Category.assoc]

/-- Varying the representing point gives a single trivial Kan fibration over B. -/
theorem evaluation_rlp (adj : Over.pullback (arrowEndpoint B 1) ⊣ R) (p : Over B) (hp : rightFibrations p.hom) :
    (monomorphisms SSet.{u}).rlp (evaluation adj p).left := by
  intro U V j hj
  let : Mono j := hj
  refine ⟨fun {a b} sq ↦ ?_⟩
  let v := b ≫ p.hom
  let T := Over.mk (j ≫ v)
  let W := Over.mk v
  let i : T ⟶ W := Over.homMk j rfl
  let u : T ⟶ (Over.pullback s ⋙ R).obj p := Over.homMk a (by
    change a ≫ _ = j ≫ b ≫ p.hom
    rw [← (evaluation adj p).w, ← Category.assoc, sq.w, Category.assoc])
  let A := sectionAdjunction adj
  let h := (A.homEquiv T p).symm u
  have h₁ : identities (j ≫ v) ≫ h.left = j ≫ b :=
    (congrArg Over.Hom.left (evaluation_transpose adj p T u)).symm.trans sq.w
  obtain ⟨c, ha, hb, hc⟩ := extend_over_identities v j p.hom hp h.left b h.w rfl h₁
  let c₀ : (diagram B).obj W ⟶ p := Over.homMk c hc
  let d := (A.homEquiv W p) c₀
  have hd : i ≫ d = u := by
    apply (A.homEquiv T p).symm.injective
    rw [Adjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply]
    exact Over.OverMorphism.ext ha
  refine CommSq.HasLift.mk' ⟨d.left, congrArg Over.Hom.left hd, ?_⟩
  have e := congrArg Over.Hom.left (evaluation_transpose adj p W d)
  change d.left ≫ (evaluation adj p).left = _ at e
  rw [show ((sectionAdjunction adj).homEquiv W p).symm d = c₀
    from Equiv.symm_apply_apply _ _] at e
  exact e.trans hb

/-- The actual dependent product of the source pullback is right fibrant over B. -/
theorem rightFibrations_family (adj : Over.pullback (arrowEndpoint B 1) ⊣ R) (p : Over B) (hp : rightFibrations p.hom) :
    rightFibrations ((Over.pullback s ⋙ R).obj p).hom := by
  rw [← (evaluation adj p).w]
  refine rightFibrations.comp_mem _ _ ?_ hp
  intro A C i hi
  have hm : Mono i := by
    obtain @⟨n, k, hk⟩ := hi
    infer_instance
  exact evaluation_rlp adj p hp i hm

/-- The section is the transpose of one simultaneous transport lift on the actual
arrow family over p. The lift has the specified endpoint and fixes all identities. -/
theorem transport_section (adj : Over.pullback (arrowEndpoint B 1) ⊣ R) (p : Over B) (hp : rightFibrations p.hom) :
    ∃ (g : p ⟶ (Over.pullback s ⋙ R).obj p) (L : pullback p.hom t ⊗ I ⟶ p.left),
      g ≫ evaluation adj p = 𝟙 p ∧
      identities p.hom ▷ I ≫ L = fst p.left I ∧
      SSet.ι₁ ≫ L = pullback.fst p.hom t ∧
      L ≫ p.hom = targetCylinder p.hom ≫ pullback.snd p.hom t ≫ s ∧
      SSet.ι₀ ≫ L = (((sectionAdjunction adj).homEquiv p p).symm g).left := by
  let v := p.hom
  let H := targetCylinder v ≫ pullback.snd v t ≫ s
  have h₀ : SSet.ι₁ ≫ fst p.left I = identities v ≫ pullback.fst v t := by simp
  have hD : fst p.left I ≫ p.hom = identities v ▷ I ≫ H := by
    dsimp only [H]
    rw [← Category.assoc, targetCylinder_identities, Category.assoc, identities_snd_assoc,
      constantPath_endpoint]
    simp [v]
  have h₁ : pullback.fst v t ≫ p.hom = SSet.ι₁ ≫ H := by
    dsimp only [H]
    rw [targetCylinder_one_assoc, identities_snd_assoc, constantPath_endpoint, Category.comp_id]
  obtain ⟨L, hl, he, hpL⟩ := exists_relativeCylinderLift_of_rightFibrations
    (identities v) p.hom hp (fst p.left I) (pullback.fst v t) H h₀ hD h₁
  let m : (diagram B).obj p ⟶ p := Over.homMk (SSet.ι₀ ≫ L) (by
    rw [Category.assoc, hpL]
    dsimp only [H]
    rw [targetCylinder_zero_assoc]
    rfl)
  let g := ((sectionAdjunction adj).homEquiv p p) m
  refine ⟨g, L, ?_, hl, he, hpL, ?_⟩
  · rw [evaluation_transpose, show ((sectionAdjunction adj).homEquiv p p).symm g = m
      from Equiv.symm_apply_apply _ _]
    apply Over.OverMorphism.ext
    change identities v ≫ SSet.ι₀ ≫ L = 𝟙 p.left
    rw [← SSet.ι₀_comp_assoc, hl, SSet.ι₀_fst]
  · rw [show ((sectionAdjunction adj).homEquiv p p).symm g = m
      from Equiv.symm_apply_apply _ _]
    rfl

/-- A section has an inverse law given by a coherent cylinder over the coefficient. -/
theorem section_comparison (adj : Over.pullback (arrowEndpoint B 1) ⊣ R) (p : Over B)
    (hp : rightFibrations p.hom) (g : p ⟶ (Over.pullback s ⋙ R).obj p)
    (hg : g ≫ evaluation adj p = 𝟙 p) :
    let X := ((Over.pullback s ⋙ R).obj p).left
    let e := (evaluation adj p).left
    ∃ H : X ⊗ coherentIso ⟶ X,
      lift (𝟙 X) (SSet.const coherentIso.x₀) ≫ H = e ≫ g.left ∧
      lift (𝟙 X) (SSet.const coherentIso.x₁) ≫ H = 𝟙 X ∧ H ≫ e = fst X coherentIso ≫ e := by
  have he := congrArg Over.Hom.left hg
  change g.left ≫ (evaluation adj p).left = 𝟙 p.left at he
  exact exists_coherentHomotopy_over_of_rlp_monomorphisms (evaluation_rlp adj p hp)
    (by rw [Category.assoc, he, Category.comp_id]) (Category.id_comp _)

end
end LeanFormalizations.Quasicategories.ContravariantYonedaFamily
