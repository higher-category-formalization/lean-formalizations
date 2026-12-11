module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import LeanFormalizations.Quasicategories.ConeFibersPushouts
public import LeanFormalizations.Quasicategories.OvercategoryRelativeComparison

/-!
# Relative overcategory restriction over a fixed diagram

Fix an ambient diagram in the base. Two relative overcategories with
that same parameter have a restriction map between their actual
pullbacks. This restriction is a base change of the relative
overcategory comparison, with the specified diagram projection.

[HTT Proposition 2.4.1.7 proof](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L114-L129)
-/

public section

universe v u

open CategoryTheory Limits
open scoped CategoryTheory.Prod

namespace LeanFormalizations.Quasicategories

variable {C : Type u} [Category.{v} C]

/-- The comparison to the intermediate pullback is itself a pullback along
the change of parameter. -/
theorem isPullback_relativeComparison_parameter
    {A S T U AP : C} (α : A ⟶ S) (s : T ⟶ S) (f : U ⟶ T) [HasPullback α s]
    {a : AP ⟶ A} {uA : AP ⟶ U} (hA : IsPullback a uA α (f ≫ s)) :
    let k := pullback.lift a (uA ≫ f) (by rw [Category.assoc, hA.w])
    IsPullback k uA (pullback.snd α s) f := by
  dsimp only
  let k := pullback.lift a (uA ≫ f) (by rw [Category.assoc, hA.w])
  have hk₁ : k ≫ pullback.fst α s = a := pullback.lift_fst _ _ _
  have hk₂ : k ≫ pullback.snd α s = uA ≫ f := pullback.lift_snd _ _ _
  exact IsPullback.of_right (hk₁.symm ▸ hA) hk₂ (IsPullback.of_hasPullback α s)

/-- The map between two pullbacks over a common base is the base change of
the corresponding comparison into the intermediate pullback. -/
theorem isPullback_relativeComparison_baseChange
    {A B S T U AP BP : C} (α : A ⟶ S) (β : B ⟶ T) (r : B ⟶ A)
    (s : T ⟶ S) (f : U ⟶ T) [HasPullback α s]
    (h : r ≫ α = β ≫ s)
    {a : AP ⟶ A} {uA : AP ⟶ U} {b : BP ⟶ B} {uB : BP ⟶ U}
    (hA : IsPullback a uA α (f ≫ s))
    (hB : IsPullback b uB β f) :
    let k := pullback.lift a (uA ≫ f) (by rw [Category.assoc, hA.w])
    let j := hA.lift (b ≫ r) uB (by rw [Category.assoc, h, ← Category.assoc, hB.w, Category.assoc])
    IsPullback b j (pullback.lift r β h) k := by
  dsimp only
  let k := pullback.lift a (uA ≫ f) (by rw [Category.assoc, hA.w])
  let j := hA.lift (b ≫ r) uB (by rw [Category.assoc, h, ← Category.assoc, hB.w, Category.assoc])
  let g := pullback.lift r β h
  have hk₁ : k ≫ pullback.fst α s = a := pullback.lift_fst _ _ _
  have hk₂ : k ≫ pullback.snd α s = uA ≫ f := pullback.lift_snd _ _ _
  have hj₁ : j ≫ a = b ≫ r := hA.lift_fst _ _ _
  have hj₂ : j ≫ uA = uB := hA.lift_snd _ _ _
  have lower : IsPullback k uA (pullback.snd α s) f :=
    isPullback_relativeComparison_parameter α s f hA
  have hg₁ : g ≫ pullback.fst α s = r := pullback.lift_fst _ _ _
  have hg₂ : g ≫ pullback.snd α s = β := pullback.lift_snd _ _ _
  have comm : b ≫ g = j ≫ k := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, hg₁, hk₁, hj₁]
    · rw [Category.assoc, Category.assoc, hg₂, hk₂, ← Category.assoc, hj₂, hB.w]
  exact IsPullback.of_bot (hj₂.symm ▸ hg₂.symm ▸ hB) comm lower

/-- First restricting an overcategory to one diagram shape and then to a
second agrees with restriction along their composite. -/
theorem leftJoinExtensionsRestrictTo_comp {K L M X : SSet.{u}}
    (i : K ⟶ L) (j : L ⟶ M) {p : M ⟶ X} {q : L ⟶ X} {r : K ⟶ X}
    (hq : j ≫ p = q) (hr : i ≫ q = r) :
    leftJoinExtensionsRestrictTo j hq ≫ leftJoinExtensionsRestrictTo i hr =
      leftJoinExtensionsRestrictTo (i ≫ j)
        ((Category.assoc i j p).trans ((congrArg (i ≫ ·) hq).trans hr)) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  apply Under.UnderMorphism.ext
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, leftJoinExtensionsRestrictTo_app_right]
  let T := SSet.stdSimplex.obj d.unop
  let f : simplicialJoin T M ⟶ X := t.right
  change simplicialJoinBifunctor.map (𝟙 T ×ₘ i) ≫
    simplicialJoinBifunctor.map (𝟙 T ×ₘ j) ≫ f =
      simplicialJoinBifunctor.map (𝟙 T ×ₘ (i ≫ j)) ≫ f
  rw [← Category.assoc, ← Functor.map_comp, CategoryTheory.prod_comp, Category.id_comp]

/-- Over a fixed ambient diagram in the base, the relative slice restriction
is a pullback of the actual relative overcategory comparison. -/
theorem isPullback_leftJoinExtensionsRelativeComparison_baseChange
    {K L M X Y : SSet.{u}} (i : K ⟶ L) (j : L ⟶ M)
    (b : L ⟶ X) (q : X ⟶ Y) (t : M ⟶ Y) (ht : j ≫ t = b ≫ q) :
    let α := leftJoinExtensionsPostcomp (i ≫ b) q ≫ (leftJoinExtensionsAssocIso i b q).hom
    let β := leftJoinExtensionsPostcomp b q
    let s := leftJoinExtensionsRestrict i (b ≫ q)
    let f := leftJoinExtensionsRestrictTo j ht
    let k := pullback.lift (pullback.fst α (f ≫ s)) (pullback.snd α (f ≫ s) ≫ f)
      ((pullback.condition (f := α) (g := f ≫ s)).trans (Category.assoc _ _ _).symm)
    let hA := IsPullback.of_hasPullback α (f ≫ s)
    let r := leftJoinExtensionsRestrict i b
    let g := hA.lift (pullback.fst β f ≫ r) (pullback.snd β f)
      (by
        calc
          _ = pullback.fst β f ≫ (r ≫ α) := Category.assoc _ _ _
          _ = pullback.fst β f ≫ (β ≫ s) :=
            congrArg (pullback.fst β f ≫ ·) (leftJoinExtensionsRestrict_postcomp i b q)
          _ = (pullback.fst β f ≫ β) ≫ s := (Category.assoc _ _ _).symm
          _ = (pullback.snd β f ≫ f) ≫ s := congrArg (· ≫ s) pullback.condition
          _ = _ := Category.assoc _ _ _)
    IsPullback (pullback.fst β f) g (leftJoinExtensionsRelativeComparison i b q) k := by
  dsimp only
  exact isPullback_relativeComparison_baseChange _ _ _ _ _
    (leftJoinExtensionsRestrict_postcomp i b q) (IsPullback.of_hasPullback _ _)
    (IsPullback.of_hasPullback _ _)

end LeanFormalizations.Quasicategories
