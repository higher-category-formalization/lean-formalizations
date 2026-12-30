import LeanFormalizations.Quasicategories.OvercategoryRelativeLiftEquivalence
import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout

/-!
# Regression tests for the actual relative slice lifting correspondence
-/

open CategoryTheory Limits
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

-- Inverse adjunction recovers the two specified joined restrictions and the
-- specified lower map from the three components of the transposed square.
set_option backward.isDefEq.respectTransparency false in
example {A B K L X Y : SSet.{u}} (i : A ⟶ B) (j : K ⟶ L) (q : X ⟶ Y)
    (P : (Functor.curry.obj simplicialJoinBifunctor).PushoutObjObj i j)
    {a : P.pt ⟶ X} {b : simplicialJoin B L ⟶ Y} (sq : CommSq a P.ι q b) :
    let d := simplicialJoinInr A L ≫ P.inr ≫ a
    let φ := (leftJoinExtensionsRelativeLiftEquiv i j q P sq).1
    (((simplicialJoinUnderRightAdjunction L).homEquiv A (Under.mk d)).symm φ.left).right =
        P.inr ≫ a ∧
      (((simplicialJoinUnderRightAdjunction K).homEquiv B (Under.mk (j ≫ d))).symm
          (φ.right ≫ pullback.fst _ _)).right = P.inl ≫ a ∧
      (((simplicialJoinUnderRightAdjunction L).homEquiv B (Under.mk (d ≫ q))).symm
          (φ.right ≫ pullback.snd _ _)).right = b := by
  intro d φ
  simp [d, φ, leftJoinExtensionsRelativeLiftEquiv, Arrow.homMk, Arrow.Hom.left, Arrow.Hom.right]

-- Converting a particular lift agrees with transposing its underlying map.
set_option backward.isDefEq.respectTransparency false in
example {A B K L X Y : SSet.{u}} (i : A ⟶ B) (j : K ⟶ L) (q : X ⟶ Y)
    (P : (Functor.curry.obj simplicialJoinBifunctor).PushoutObjObj i j)
    {a : P.pt ⟶ X} {b : simplicialJoin B L ⟶ Y} (sq : CommSq a P.ι q b)
    (l : sq.LiftStruct) :
    let d := simplicialJoinInr A L ≫ P.inr ≫ a
    let m := (leftJoinExtensionsRelativeLiftEquiv i j q P sq).2 l
    (((simplicialJoinUnderRightAdjunction L).homEquiv B (Under.mk d)).symm m.l).right =
      l.l := by
  intro d m
  simp [d, m, leftJoinExtensionsRelativeLiftEquiv]

-- A relative filler gives both equations against the original joined map.
example {A B K L X Y : SSet.{u}} (i : A ⟶ B) (j : K ⟶ L) (q : X ⟶ Y)
    (P : (Functor.curry.obj simplicialJoinBifunctor).PushoutObjObj i j)
    {a : P.pt ⟶ X} {b : simplicialJoin B L ⟶ Y} (sq : CommSq a P.ι q b)
    (m : Arrow.LiftStruct (leftJoinExtensionsRelativeLiftEquiv i j q P sq).1) :
    ∃ l : simplicialJoin B L ⟶ X, P.ι ≫ l = a ∧ l ≫ q = b := by
  let l := (leftJoinExtensionsRelativeLiftEquiv i j q P sq).2.symm m
  exact ⟨l.l, l.fac_left, l.fac_right⟩

private noncomputable def joinedUnion {B L : SSet.{u}} (A : B.Subcomplex) (K : L.Subcomplex) :
    (simplicialJoin B L).Subcomplex :=
  SSet.Subcomplex.range (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 L)) ⊔
    SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 B ×ₘ K.ι))

private noncomputable def joinedUnionPushout {B L : SSet.{u}}
    (A : B.Subcomplex) (K : L.Subcomplex) :
    (Functor.curry.obj simplicialJoinBifunctor).PushoutObjObj A.ι K.ι where
  pt := joinedUnion A K
  inl := (joinedUnion A K).lift (simplicialJoinBifunctor.map (𝟙 B ×ₘ K.ι)) le_sup_right
  inr := (joinedUnion A K).lift (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 L)) le_sup_left
  isPushout := (simplicialJoin_subcomplex_isPushout A K (Q := joinedUnion A K) rfl).flip
  ι := (joinedUnion A K).ι
  inl_ι := SSet.Subcomplex.lift_ι _ _
  inr_ι := SSet.Subcomplex.lift_ι _ _

-- The actual union and its inclusion instantiate the correspondence directly.
example {B L X Y : SSet.{u}} (A : B.Subcomplex) (K : L.Subcomplex) (q : X ⟶ Y)
    {a : (joinedUnion A K : SSet.{u}) ⟶ X} {b : simplicialJoin B L ⟶ Y}
    (sq : CommSq a (joinedUnion A K).ι q b) :
    Nonempty sq.LiftStruct ↔
      Nonempty (Arrow.LiftStruct
        (leftJoinExtensionsRelativeLiftEquiv A.ι K.ι q (joinedUnionPushout A K) sq).1) :=
  Equiv.nonempty_congr (leftJoinExtensionsRelativeLiftEquiv A.ι K.ι q (joinedUnionPushout A K) sq).2

end LeanFormalizations.Quasicategories
