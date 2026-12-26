module

public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal

/-!
# Derived colimits over an index with a terminal object

For objectwise weak equivalences, a terminal index computes the colimit already before
deriving. We identify the *comparison morphism* of any total left derived colimit, not
a colimit taken in the homotopy category. The singleton case tests the target printed in
[HTT Proposition A.3.5.10, April 2017, p. 895](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=913).
-/

@[expose] public section

open CategoryTheory Limits

namespace LeanFormalizations.TerminalDerivedColimit

variable {J C : Type*} [Category* J] [Category* C] {t : J} (ht : IsTerminal t)

include ht in
/-- A terminal index supplies all colimits of this shape, without assuming any colimits in `C`. -/
theorem hasColimits (C : Type*) [Category* C] : HasColimitsOfShape J C :=
  ⟨fun F ↦ ⟨⟨_, colimitOfDiagramTerminal ht F⟩⟩⟩

variable [HasColimitsOfShape J C]

/-- The ordinary comparison for the chosen colimit, natural in the whole diagram. -/
noncomputable def evaluationIso : (colim : (J ⥤ C) ⥤ C) ≅ (evaluation J C).obj t :=
  NatIso.ofComponents
    (fun F ↦ (colimit.isColimit F).coconePointUniqueUpToIso (colimitOfDiagramTerminal ht F))
    (fun {F G} f ↦ by
      apply colimit.hom_ext
      intro j
      change colimit.ι F j ≫ colimMap f ≫ _ = colimit.ι F j ≫ _ ≫ f.app t
      rw [ι_colimMap_assoc, colimit.comp_coconePointUniqueUpToIso_hom,
        colimit.comp_coconePointUniqueUpToIso_hom_assoc]
      exact (f.naturality (ht.from j)).symm)

/-- The comparison carries each original colimit leg to the map to the terminal stage. -/
theorem leg_evaluation (F : J ⥤ C) (j : J) :
    colimit.ι F j ≫ (evaluationIso ht).hom.app F = F.map (ht.from j) :=
  colimit.comp_coconePointUniqueUpToIso_hom (colimitOfDiagramTerminal ht F) j

variable (W : MorphismProperty C) {H : Type*} [Category* H] (Q : C ⥤ H) [Q.IsLocalization W]

include ht in
/-- Localized colimit inverts objectwise weak equivalences because evaluation does. -/
theorem inverts : (W.functorCategory J).IsInvertedBy ((colim : (J ⥤ C) ⥤ C) ⋙ Q) := by
  apply (MorphismProperty.IsInvertedBy.iff_of_iso _ (Functor.isoWhiskerRight (evaluationIso ht) Q)).2
  exact fun _ _ f hf ↦ Localization.inverts Q W (f.app t) (hf t)

include ht in
/-- Existence of the pointwise left derived colimit for this shape. -/
theorem hasPointwise : ((colim : (J ⥤ C) ⥤ C) ⋙ Q).HasPointwiseLeftDerivedFunctor
    (W.functorCategory J) := Functor.hasPointwiseLeftDerivedFunctor_of_inverts _ (inverts ht W Q)

variable {D : Type*} [Category* D] (L : (J ⥤ C) ⥤ D) [L.IsLocalization (W.functorCategory J)]
    (LF : D ⥤ H) (α : L ⋙ LF ⟶ colim ⋙ Q) [LF.IsLeftDerivedFunctor α (W.functorCategory J)]

include ht W in
/-- Any total left derived colimit has invertible comparison, evaluated on the original diagram. -/
theorem comparison_isIso : IsIso α :=
  Functor.isIso_of_isLeftDerivedFunctor_of_inverts LF α (inverts ht W Q)

/-- The computed derived colimit is the original terminal stage after localization. -/
noncomputable def atTerminal (F : J ⥤ C) : LF.obj (L.obj F) ≅ Q.obj (F.obj t) := by
  letI := comparison_isIso ht W Q L LF α
  exact asIso (α.app F) ≪≫ Q.mapIso ((evaluationIso ht).app F)

/-- The isomorphism is the given derived comparison followed by the ordinary evaluation. -/
theorem atTerminal_hom (F : J ⥤ C) : (atTerminal ht W Q L LF α F).hom =
    α.app F ≫ Q.map ((evaluationIso ht).hom.app F) := rfl

end LeanFormalizations.TerminalDerivedColimit
