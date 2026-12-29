module

public import LeanFormalizations.Quasicategories.KanSquareReplacementCriteria

/-!
# Homotopy-Cartesian comparison with four moving corners

A compatible change of the four Kan corners by homotopy equivalences preserves and
reflects the test on the original commutative squares. For arbitrary simplicial sets we
keep a separate predicate using all four functorial Kan replacements. Its invariance
uses maps inverted by the Kan homotopy category, not point-set homotopy inverses on
nonfibrant objects.
-/

@[expose] public section
open CategoryTheory Limits HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen
universe u
namespace LeanFormalizations.Quasicategories.KanSquare
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {P A B S P' A' B' S' : SSet.{u}} {x : P ⟶ A} {y : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}
    {x' : P' ⟶ A'} {y' : P' ⟶ B'} {f' : A' ⟶ S'} {g' : B' ⟶ S'}

section Kan
variable [A.KanComplex] [B.KanComplex] [S.KanComplex] [A'.KanComplex] [B'.KanComplex] [S'.KanComplex]

omit [B.KanComplex] [B'.KanComplex] in
theorem middle_he (a : A ⟶ A') (z : S ⟶ S') (h : f ≫ z = a ≫ f') (ea : HE a) :
    HE (hornData.mapZ (Arrow.homMk a z h.symm : Arrow.mk f ⟶ Arrow.mk f')) := by
  apply (cancel_left (factor f).i _ (factor_he f)).1
  rw [hornData.i_mapZ]
  exact (cancel_right a (factor f').i (factor_he f')).2 ea

theorem map_he (a : A ⟶ A') (b : B ⟶ B') (z : S ⟶ S') (ha : f ≫ z = a ≫ f') (hb : g ≫ z = b ≫ g')
    (ea : HE a) (eb : HE b) (ez : HE z) : HE (map a b z ha hb) :=
  hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (hornData.mapZ (Arrow.homMk b z hb.symm)) (hornData.mapZ (Arrow.homMk a z ha.symm)) z
    (hornData.mapZ_p _) (hornData.mapZ_p _) (middle_he b z hb eb) (middle_he a z ha ea) ez

variable [P.KanComplex] [P'.KanComplex]

/-- Two strictly commuting Kan squares related by four compatible homotopy equivalences. -/
theorem moving_iff (sq : CommSq x y f g) (sq' : CommSq x' y' f' g')
    (u : P ⟶ P') (a : A ⟶ A') (b : B ⟶ B') (z : S ⟶ S')
    (ha : f ≫ z = a ≫ f') (hb : g ≫ z = b ≫ g') (hx : x ≫ a = u ≫ x') (hy : y ≫ b = u ≫ y')
    (eu : HE u) (ea : HE a) (eb : HE b) (ez : HE z) :
    IsHomotopyCartesian x y f g ↔ IsHomotopyCartesian x' y' f' g' := by
  rw [iff_gap sq, iff_gap sq', ← cancel_right (gap sq) _ (map_he a b z ha hb ea eb ez),
    gap_map sq sq' a b z ha hb u hx hy, cancel_left u _ eu]

end Kan

/-- The compatibility after applying a functor to a strict comparison. -/
theorem mapped_eq (F : SSet.{u} ⥤ SSet.{u}) {L M N Q : SSet.{u}} {a : L ⟶ M} {b : M ⟶ Q}
    {c : L ⟶ N} {d : N ⟶ Q} (h : a ≫ b = c ≫ d) : F.map a ≫ F.map b = F.map c ≫ F.map d := by
  rw [← F.map_comp, ← F.map_comp, h]

/-- A different test on non-Kan inputs: first replace the whole square functorially. -/
def AfterKan (x : P ⟶ A) (y : P ⟶ B) (f : A ⟶ S) (g : B ⟶ S) : Prop :=
  IsHomotopyCartesian (kanReplacement.map x) (kanReplacement.map y) (kanReplacement.map f) (kanReplacement.map g)

attribute [local instance] kanComplex_kanReplacement

/-- On Kan complexes the units compare the raw and the all-corner-replaced tests. -/
theorem iff_afterKan [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex] (sq : CommSq x y f g) :
    IsHomotopyCartesian x y f g ↔ AfterKan x y f g :=
  moving_iff sq ⟨mapped_eq kanReplacement sq.w⟩ _ _ _ _ (kanReplacementUnit.naturality f)
    (kanReplacementUnit.naturality g) (kanReplacementUnit.naturality x) (kanReplacementUnit.naturality y)
    (hasSimplicialHomotopyInverse_kanReplacementUnit P) (hasSimplicialHomotopyInverse_kanReplacementUnit A)
    (hasSimplicialHomotopyInverse_kanReplacementUnit B) (hasSimplicialHomotopyInverse_kanReplacementUnit S)

/-- Replacing a map inverted by the Kan localization gives an actual simplicial homotopy inverse. -/
theorem he_replaced {X Y : SSet.{u}} (u : X ⟶ Y) [h : IsIso (toKanHomotopyCategory.map u)] :
    HE (kanReplacement.map u) :=
  (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse
    (X := replacementClassObj X) (Y := replacementClassObj Y) _).1 h

/-- The all-corner-replaced test transports along Kan-local equivalences without any
Kan assumptions on the four original corners. -/
theorem afterKan_moving (sq : CommSq x y f g) (sq' : CommSq x' y' f' g')
    (u : P ⟶ P') (a : A ⟶ A') (b : B ⟶ B') (z : S ⟶ S')
    (ha : f ≫ z = a ≫ f') (hb : g ≫ z = b ≫ g') (hx : x ≫ a = u ≫ x') (hy : y ≫ b = u ≫ y')
    [IsIso (toKanHomotopyCategory.map u)] [IsIso (toKanHomotopyCategory.map a)]
    [IsIso (toKanHomotopyCategory.map b)] [IsIso (toKanHomotopyCategory.map z)] :
    AfterKan x y f g ↔ AfterKan x' y' f' g' :=
  moving_iff ⟨mapped_eq kanReplacement sq.w⟩ ⟨mapped_eq kanReplacement sq'.w⟩
    _ _ _ _ (mapped_eq kanReplacement ha) (mapped_eq kanReplacement hb) (mapped_eq kanReplacement hx)
    (mapped_eq kanReplacement hy) (he_replaced u) (he_replaced a) (he_replaced b) (he_replaced z)

end
end LeanFormalizations.Quasicategories.KanSquare
