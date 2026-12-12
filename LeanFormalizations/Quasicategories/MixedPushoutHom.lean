module

public import LeanFormalizations.Quasicategories.MixedCategoryPushout
public import Mathlib.CategoryTheory.HomCongr

/-!
# Forward morphisms after collapsing a full block

The [calculation of Q in HTT §2.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L261-L283)
requires an identification of the forward Hom in each degree, compatible
with maps of cones and changes of degree. We transport the calculation of
`MixedCategoryPushout` to any strict pushout in `Cat`. Checking the action
on mixed arrows then suffices for naturality on the entire Hom.
-/

public section

open CategoryTheory Limits
open LeanFormalizations.Quasicategories.MixedCategoryPushout

universe u

namespace LeanFormalizations.Quasicategories.MixedPushoutHom

variable {A B C P M : Type u} [SmallCategory A] [SmallCategory B] [SmallCategory C]
  {j : A ⥤ B} {t : B} {β : ∀ i, (j.obj i ⟶ t) → M} {F : B ⥤ C} {x y : C}

/-- An identification of the forward Hom with the given labels, including
the endpoint equalities and the value on each mixed arrow. -/
structure Identification {j : A ⥤ B} {t : B} (β : ∀ i, (j.obj i ⟶ t) → M)
    (F : B ⥤ C) (x y : C) where
  left : ∀ i, F.obj (j.obj i) = x
  right : F.obj t = y
  equiv : (x ⟶ y) ≃ M
  mixed : ∀ i (b : j.obj i ⟶ t),
    equiv (eqToHom (left i).symm ≫ F.map b ≫ eqToHom right) = β i b

private def lineEquiv (M : Type u) :
    ((WalkingParallelFamily.zero : WalkingParallelFamily M) ⟶ .one) ≃ M where
  toFun | .line m => m
  invFun := WalkingParallelFamily.Hom.line
  left_inv := by rintro ⟨m⟩; rfl
  right_inv _ := rfl

/-- A category with precisely the two indicated objects, only identity
endomorphisms and no morphisms back from the second to the first. -/
structure MarkedShape (x y : C) : Prop where
  distinct : x ≠ y
  cover : ∀ z : C, z = x ∨ z = y
  endo : ∀ z : C, Subsingleton (z ⟶ z)
  back : IsEmpty (y ⟶ x)

/-- The full description of the pushout, retaining the forward Hom calculation. -/
structure Description {j : A ⥤ B} {t : B} (β : ∀ i, (j.obj i ⟶ t) → M)
    (F : B ⥤ C) (x y : C) extends Identification β F x y where
  shape : MarkedShape x y

private theorem parallel_endo (z : WalkingParallelFamily M) : Subsingleton (z ⟶ z) := by
  constructor
  intro a b
  cases z <;> cases a <;> cases b <;> rfl

private theorem shapeOfIso (e : Cat.of C ≅ Cat.of (WalkingParallelFamily M))
    (hx : e.hom.toFunctor.obj x = .zero) (hy : e.hom.toFunctor.obj y = .one) :
    MarkedShape x y where
  distinct he := by
    have eq : (WalkingParallelFamily.zero : WalkingParallelFamily M) = .one :=
      hx.symm.trans ((congrArg e.hom.toFunctor.obj he).trans hy)
    cases eq
  cover z := by
    have inj : Function.Injective e.hom.toFunctor.obj := (Cat.objects.mapIso e).toEquiv.injective
    cases hz : e.hom.toFunctor.obj z with
    | zero => exact .inl (inj (hz.trans hx.symm))
    | one => exact .inr (inj (hz.trans hy.symm))
  endo z := by
    have hz := parallel_endo (e.hom.toFunctor.obj z)
    exact ⟨fun a b ↦ (Cat.equivOfIso e).fullyFaithfulFunctor.homEquiv.injective (hz.elim _ _)⟩
  back := by
    constructor
    intro f
    have g : (WalkingParallelFamily.one : WalkingParallelFamily M) ⟶ .zero :=
      eqToHom hy.symm ≫ e.hom.toFunctor.map f ≫ eqToHom hx
    cases g

/-- Transport the entire two-object description through the strict pushout isomorphism. -/
noncomputable def describeIsPushout [SmallCategory P] [Subsingleton P]
    [∀ p : P, Subsingleton (p ⟶ p)] [j.Full] (h : Block j t) (q : Presentation β)
    {k : A ⥤ P} {R : P ⥤ C} (p : P)
    (hp : IsPushout j.toCatHom k.toCatHom F.toCatHom R.toCatHom) :
    Description β F (R.obj p) (F.obj t) := by
  let π := (exists_isPushout h q k p).choose
  have c : Collapses β π := (exists_isPushout h q k p).choose_spec.1
  have hp' := (exists_isPushout h q k p).choose_spec.2
  let e := hp.isoIsPushout _ _ hp'
  let G := e.hom.toFunctor
  have hf : F ⋙ G = π := congrArg Cat.Hom.toFunctor (hp.inl_isoIsPushout_hom _ _ hp')
  have ex : G.obj (R.obj p) = .zero :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor (hp.inr_isoIsPushout_hom _ _ hp')) p
  have ey : G.obj (F.obj t) = .one := (Functor.congr_obj hf t).trans c.right
  have hw : j ⋙ F = k ⋙ R := congrArg Cat.Hom.toFunctor hp.w
  have l (i : A) : F.obj (j.obj i) = R.obj p :=
    (Functor.congr_obj hw i).trans (congrArg R.obj (Subsingleton.elim (k.obj i) p))
  refine ⟨⟨l, rfl, (Cat.equivOfIso e).fullyFaithfulFunctor.homEquiv.trans
    ((Iso.homCongr (eqToIso ex) (eqToIso ey)).trans (lineEquiv M)), ?_⟩, shapeOfIso e ex ey⟩
  intro i b
  change lineEquiv M (eqToHom ex.symm ≫ G.map (eqToHom (l i).symm ≫ F.map b ≫ 𝟙 _) ≫
    eqToHom ey) = _
  apply (lineEquiv M).eq_symm_apply.mp
  have hb := Functor.congr_hom hf b
  simp only [Functor.comp_map, Functor.comp_obj, c.mixed] at hb
  simp only [Category.comp_id, Functor.map_comp, eqToHom_map, hb, Category.assoc,
    eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

/-- In any pushout collapsing a full block to a point the mixed classes
parametrize the Hom from the image of the point to the image of the tip. -/
noncomputable def ofIsPushout [SmallCategory P] [Subsingleton P]
    [∀ p : P, Subsingleton (p ⟶ p)] [j.Full] (h : Block j t) (q : Presentation β)
    {k : A ⥤ P} {R : P ⥤ C} (p : P)
    (hp : IsPushout j.toCatHom k.toCatHom F.toCatHom R.toCatHom) :
    Identification β F (R.obj p) (F.obj t) :=
  (describeIsPushout h q p hp).toIdentification

/-- Every forward morphism is represented by a mixed arrow. -/
theorem Identification.exists_mixed (e : Identification β F x y) (q : Presentation β)
    (a : x ⟶ y) : ∃ (i : A) (b : j.obj i ⟶ t),
      eqToHom (e.left i).symm ≫ F.map b ≫ eqToHom e.right = a := by
  obtain ⟨i, b, hb⟩ := q.onto (e.equiv a)
  exact ⟨i, b, e.equiv.injective ((e.mixed i b).trans hb)⟩

variable {A' B' C' M' : Type u} [SmallCategory A'] [SmallCategory B'] [SmallCategory C']
  {j' : A' ⥤ B'} {t' : B'} {β' : ∀ i, (j'.obj i ⟶ t') → M'} {F' : B' ⥤ C'} {x' y' : C'}

/-- Naturality for any functor on the pushouts intertwining the cone legs
and preserving the endpoints. The function on mixed classes need only
agree on the original mixed arrows. Neither function need be injective. -/
theorem Identification.naturality (e : Identification β F x y) (e' : Identification β' F' x' y')
    (q : Presentation β) (u : B ⥤ B') (f : A → A')
    (hi : ∀ i, u.obj (j.obj i) = j'.obj (f i)) (ht : u.obj t = t') (g : M → M')
    (hβ : ∀ i (b : j.obj i ⟶ t),
      β' (f i) (eqToHom (hi i).symm ≫ u.map b ≫ eqToHom ht) = g (β i b))
    (v : C ⥤ C') (h : F ⋙ v = u ⋙ F') (hx : v.obj x = x') (hy : v.obj y = y') (a : x ⟶ y) :
    e'.equiv (eqToHom hx.symm ≫ v.map a ≫ eqToHom hy) = g (e.equiv a) := by
  obtain ⟨i, b, rfl⟩ := e.exists_mixed q a
  rw [e.mixed, ← hβ, ← e'.mixed]
  apply congrArg e'.equiv
  have hb := Functor.congr_hom h b
  simp only [Functor.comp_map, Functor.comp_obj] at hb
  simp only [Functor.map_comp, eqToHom_map, hb, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

end LeanFormalizations.Quasicategories.MixedPushoutHom
