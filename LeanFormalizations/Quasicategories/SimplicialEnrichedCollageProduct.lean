module

public import LeanFormalizations.Quasicategories.SimplicialEnrichedCollage
public import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryFan

/-!
# The enriched identity collage is a product with the interval

The interval is the actual simplicial thickening of the ordinal with two objects.
Its mapping simplicial sets are terminal except in the backwards direction, where
the mapping simplicial set is empty. This identifies the product arm of the
covariant endpoint attachment in the proof of
[HTT Lemma 3.2.2.9](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L519-L525).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory
open CartesianMonoidalCategory (toUnit)

universe u v w

namespace LeanFormalizations.Quasicategories

/-- Projections which give a bijection on objects and products on hom objects
exhibit a strict product of enriched categories. -/
theorem existsUnique_enrichedProductLift {V : Type*} [Category* V] [MonoidalCategory V]
    {P C D X : Type*} [EnrichedCategory V P] [EnrichedCategory V C]
    [EnrichedCategory V D] [EnrichedCategory V X]
    (p : EnrichedFunctor V P C) (q : EnrichedFunctor V P D)
    (obj : Function.Bijective fun z ↦ (p.obj z, q.obj z))
    (hom : ∀ z z' : P, IsLimit (BinaryFan.mk (p.map z z') (q.map z z')))
    (A : EnrichedFunctor V X C) (B : EnrichedFunctor V X D) :
    ∃! G : EnrichedFunctor V X P, G.comp V p = A ∧ G.comp V q = B := by
  obtain ⟨a, f, fi, fc⟩ := A
  obtain ⟨b, g, gi, gc⟩ := B
  -- Align the object functions first so that all hom maps have the same endpoints.
  obtain ⟨e, h₁, h₂⟩ : ∃ e : X → P, (fun x ↦ p.obj (e x)) = a ∧ (fun x ↦ q.obj (e x)) = b := by
    choose e he using fun x ↦ obj.surjective (a x, b x)
    exact ⟨e, funext fun x ↦ congrArg Prod.fst (he x), funext fun x ↦ congrArg Prod.snd (he x)⟩
  subst a b
  let m (x y : X) := BinaryFan.IsLimit.lift (hom (e x) (e y)) (f x y) (g x y)
  have mp (x y : X) : m x y ≫ p.map (e x) (e y) = f x y :=
    BinaryFan.IsLimit.lift_fst (hom (e x) (e y)) _ _
  have mq (x y : X) : m x y ≫ q.map (e x) (e y) = g x y :=
    BinaryFan.IsLimit.lift_snd (hom (e x) (e y)) _ _
  have mi (x : X) : eId V x ≫ m x x = eId V (e x) := by
    apply BinaryFan.IsLimit.hom_ext (hom (e x) (e x))
    · change _ ≫ p.map _ _ = _ ≫ p.map _ _
      rw [Category.assoc, mp, fi, p.map_id]
    · change _ ≫ q.map _ _ = _ ≫ q.map _ _
      rw [Category.assoc, mq, gi, q.map_id]
  have mc (x y z : X) :
      eComp V x y z ≫ m x z = (m x y ⊗ₘ m y z) ≫ eComp V (e x) (e y) (e z) := by
    apply BinaryFan.IsLimit.hom_ext (hom (e x) (e z))
    · change _ ≫ p.map _ _ = _ ≫ p.map _ _
      rw [Category.assoc, mp, fc, Category.assoc, p.map_comp, tensorHom_comp_tensorHom_assoc,
        mp, mp]
    · change _ ≫ q.map _ _ = _ ≫ q.map _ _
      rw [Category.assoc, mq, gc, Category.assoc, q.map_comp, tensorHom_comp_tensorHom_assoc,
        mq, mq]
  refine ⟨⟨e, m, mi, mc⟩, ⟨?_, ?_⟩, ?_⟩
  · refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun x y ↦ ?_
    exact (Category.comp_id _).trans (mp x y)
  · refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun x y ↦ ?_
    exact (Category.comp_id _).trans (mq x y)
  · rintro ⟨e', m', mi', mc'⟩ ⟨hp, hq⟩
    have he : e' = e := funext fun x ↦ obj.injective
      (Prod.ext (congrFun (EnrichedFunctor.mk.inj hp).1 x) (congrFun (EnrichedFunctor.mk.inj hq).1 x))
    subst e'
    have hp' := eq_of_heq (EnrichedFunctor.mk.inj hp).2
    have hq' := eq_of_heq (EnrichedFunctor.mk.inj hq).2
    have hm : m' = m := by
      funext x y
      exact BinaryFan.IsLimit.hom_ext (hom (e x) (e y))
        ((congrFun (congrFun hp' x) y).trans (mp x y).symm)
        ((congrFun (congrFun hq' x) y).trans (mq x y).symm)
    subst m'
    rfl

namespace SimplicialEnrichedCollage

open SimplicialThickening

variable (C : Type v) [EnrichedCategory SSet.{u} C]

/-- Forget which copy of the category an object belongs to. This acts by the identity
on both pure homs and the forward mixed hom. -/
@[expose] noncomputable def identityCollageFst :
    EnrichedFunctor SSet.{u} (SimplicialEnrichedCollage (EnrichedFunctor.id SSet.{u} C)) C where
  obj
    | .inl a => a
    | .inr a => a
  map
    | .inl _, .inl _ => 𝟙 _
    | .inl _, .inr _ => 𝟙 _
    | .inr _, .inl _ => emptyIsInitial.to _
    | .inr _, .inr _ => 𝟙 _
  map_id := by rintro (a | a) <;> rfl
  map_comp := by
    rintro (a | a) (b | b) (c | c)
    all_goals try rfl
    all_goals
      apply NatTrans.ext
      funext n
      apply ConcreteCategory.hom_ext
      rintro ⟨f, g⟩
      first | exact False.elim f.property | exact False.elim g.property

/-- Between any two endpoints the thickened interval has at most one simplex in each degree. -/
theorem interval_hom_ext {X : SSet.{u}} {i j : SimplicialThickening (ULift.{u} (Fin 2))}
    (f g : X ⟶ i ⟶[SSet.{u}] j) : f = g := by
  let : Subsingleton (Path i.as j.as) := Path.subsingleton_of_forall_not_lt fun k h h' ↦ by
    change i.as.down < k.down at h
    change k.down < j.as.down at h'
    omega
  exact hom_ext_of_subsingleton f g

/-- Send the source and target blocks to the two endpoints of the thickened ordinal. -/
@[expose] noncomputable def identityCollageSnd :
    EnrichedFunctor SSet.{u} (SimplicialEnrichedCollage (EnrichedFunctor.id SSet.{u} C))
      (SimplicialThickening (ULift.{u} (Fin 2))) where
  obj
    | .inl _ => ⟨⟨0⟩⟩
    | .inr _ => ⟨⟨1⟩⟩
  map
    | .inl _, .inl _ => toUnit _ ≫ pathVertex le_rfl
    | .inl _, .inr _ => toUnit _ ≫ pathVertex (show (0 : Fin 2) ≤ 1 by decide)
    | .inr _, .inl _ => emptyIsInitial.to _
    | .inr _, .inr _ => toUnit _ ≫ pathVertex le_rfl
  map_id _ := interval_hom_ext _ _
  map_comp _ _ _ := interval_hom_ext _ _

/-- The bridge over an object projects to its identity and the unique forward interval arrow. -/
theorem mixedEdge_identityCollageProjections (a : C) :
    let I := EnrichedFunctor.id SSet.{u} C
    mixedEdge I a ≫ (identityCollageFst C).map (source I a) (target I a) = eId SSet.{u} a ∧
      mixedEdge I a ≫ (identityCollageSnd C).map (source I a) (target I a) =
        pathVertex (J := ULift.{u} (Fin 2)) (i := ⟨⟨0⟩⟩) (j := ⟨⟨1⟩⟩) (by decide) := by
  refine ⟨?_, interval_hom_ext _ _⟩
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  rintro ⟨⟩
  let I := EnrichedFunctor.id SSet.{u} C
  exact (congrArg (fun k : (a ⟶[SSet.{u}] a) ⟶ a ⟶[SSet.{u}] a ↦
    k.app n ((mixedEdge I a).app n PUnit.unit)) (e_comp_id SSet.{u} a a)).symm.trans
      (congrArg (fun k : (a ⟶[SSet.{u}] a) ⟶ a ⟶[SSet.{u}] a ↦
        k.app n ((eId SSet.{u} a).app n PUnit.unit)) (mixedEdge_precomp I a a))

private theorem identityCollage_obj_bijective :
    Function.Bijective fun x ↦ ((identityCollageFst C).obj x, (identityCollageSnd C).obj x) := by
  constructor
  · rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (congrArg Prod.fst h)
    · exact absurd (show (0 : Fin 2) = 1 from congrArg (fun z ↦ z.2.as.down) h) (by decide)
    · exact absurd (show (1 : Fin 2) = 0 from congrArg (fun z ↦ z.2.as.down) h) (by decide)
    · exact congrArg Sum.inr (congrArg Prod.fst h)
  · rintro ⟨a, ⟨⟨i⟩⟩⟩
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact ⟨.inl a, rfl⟩
    · exact ⟨.inr a, rfl⟩

private noncomputable def intervalHomLimit {A : SSet.{u}}
    {i j : SimplicialThickening (ULift.{u} (Fin 2))} (q : A ⟶ i ⟶[SSet.{u}] j) :
    IsLimit (BinaryFan.mk (𝟙 A) q) :=
  BinaryFan.IsLimit.mk _ (fun f _ ↦ f) (fun _ _ ↦ rfl)
    (fun _ _ ↦ interval_hom_ext _ _) (fun _ _ _ h _ ↦ h)

private def reverseIntervalToEmpty {i j : SimplicialThickening (ULift.{u} (Fin 2))}
    (h : ¬ i.as ≤ j.as) : (i ⟶[SSet.{u}] j) ⟶ empty where
  app _ := ↾fun p ↦ (h (Path.le (p.obj 0))).elim
  naturality := by
    intro m n f
    apply ConcreteCategory.hom_ext
    intro p
    exact (h (Path.le (p.obj 0))).elim

private noncomputable def reverseIntervalHomLimit {A : SSet.{u}}
    {i j : SimplicialThickening (ULift.{u} (Fin 2))} (h : ¬ i.as ≤ j.as)
    (p : empty ⟶ A) (q : empty ⟶ i ⟶[SSet.{u}] j) :
    IsLimit (BinaryFan.mk p q) := by
  have ext {X Y : SSet.{u}} (g : X ⟶ i ⟶[SSet.{u}] j) (f f' : X ⟶ Y) : f = f' := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact (h (Path.le ((g.app n x).obj 0))).elim
  exact BinaryFan.IsLimit.mk _ (fun _ g ↦ g ≫ reverseIntervalToEmpty h)
    (fun _ g ↦ ext g _ _) (fun _ _ ↦ interval_hom_ext _ _) (fun _ g _ _ _ ↦ ext g _ _)

/-- The two projections exhibit each simplicial hom of the identity collage as a product. -/
noncomputable def identityCollageHomIsLimit
    (x y : SimplicialEnrichedCollage (EnrichedFunctor.id SSet.{u} C)) :
    IsLimit (BinaryFan.mk ((identityCollageFst C).map x y) ((identityCollageSnd C).map x y)) := by
  rcases x with a | a <;> rcases y with b | b
  · exact intervalHomLimit _
  · exact intervalHomLimit _
  · exact reverseIntervalHomLimit (show ¬ (1 : Fin 2) ≤ 0 by decide) _ _
  · exact intervalHomLimit _

/-- The identity collage is the strict product of the simplicial category with the
thickening of the two-element ordinal. Both projection equations hold on enriched functors. -/
theorem existsUnique_identityCollageProduct {X : Type w} [EnrichedCategory SSet.{u} X]
    (A : EnrichedFunctor SSet.{u} X C)
    (B : EnrichedFunctor SSet.{u} X (SimplicialThickening (ULift.{u} (Fin 2)))) :
    ∃! G : EnrichedFunctor SSet.{u} X (SimplicialEnrichedCollage (EnrichedFunctor.id SSet.{u} C)),
      G.comp SSet.{u} (identityCollageFst C) = A ∧ G.comp SSet.{u} (identityCollageSnd C) = B :=
  existsUnique_enrichedProductLift _ _ (identityCollage_obj_bijective C)
    (identityCollageHomIsLimit C) A B

end SimplicialEnrichedCollage

end LeanFormalizations.Quasicategories
