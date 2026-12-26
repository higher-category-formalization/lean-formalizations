module

import LeanFormalizations.CategoryTheory.TerminalDerivedColimitWalking

/-! On the two-element index the initial stage has one label and the terminal stage has
two. The original leg is a proper inclusion. The derived counit still computes the latter
stage, not the former. Also check the concrete factorization and the unconditional singleton. -/

open CategoryTheory Limits
open LeanFormalizations.TerminalDerivedColimit
namespace LeanFormalizations.TerminalDerivedColimitTests
noncomputable section
set_option backward.isDefEq.respectTransparency false

private def family : Bool ⥤ Type where
  obj a := {x : Bool // x ≤ a}
  map f := ↾fun x ↦ ⟨x.val, x.property.trans (leOfHom f)⟩

private def ht : IsTerminal true := isTerminalTop
private abbrev old : family.obj false := ⟨false, le_rfl⟩
private abbrev kept : family.obj true := ⟨false, by decide⟩
private abbrev fresh : family.obj true := ⟨true, le_rfl⟩

example : (evaluationIso ht).hom.app family (colimit.ι family false old) = kept :=
  ConcreteCategory.congr_hom (leg_evaluation ht family false) old

example : ¬ ∃ x : family.obj false, (evaluationIso ht).hom.app family (colimit.ι family false x) = fresh := by
  rintro ⟨x, h⟩
  have hx := ConcreteCategory.congr_hom (leg_evaluation ht family false) x
  have bad : x.val = true := congrArg Subtype.val (hx.symm.trans h)
  exact (by decide : ¬ true ≤ false) (bad ▸ x.property)

private abbrev W := MorphismProperty.isomorphisms (Type 0)
private abbrev L := (W.functorCategory Bool).Q
private abbrev raw := (colim : (Bool ⥤ Type) ⥤ Type) ⋙ 𝟭 (Type 0)
private local instance : raw.HasPointwiseLeftDerivedFunctor (W.functorCategory Bool) :=
  hasPointwise ht W (𝟭 _)
private abbrev LF := raw.totalLeftDerived L (W.functorCategory Bool)
private abbrev counit := raw.totalLeftDerivedCounit L (W.functorCategory Bool)

-- The proof needs the total derived functor, not preservation of colimits by localization.
example : ¬ Nonempty (LF.obj (L.obj family) ≅ family.obj false) := by
  rintro ⟨e⟩
  let i := ((atTerminal ht W (𝟭 _) L LF counit family).symm ≪≫ e).toEquiv
  have sub (a b : family.obj false) : a = b := Subtype.ext ((le_antisymm a.property (Bool.false_le _)).trans
    (le_antisymm b.property (Bool.false_le _)).symm)
  exact Bool.false_ne_true (congrArg Subtype.val (i.injective (sub (i kept) (i fresh))))

open SetEnriched

example : equivalences.llp invert ∧ equivalences (𝟙 interval) ∧ invert ≫ 𝟙 interval = invert :=
  ⟨invert_llp, inferInstanceAs (Functor.IsEquivalence (𝟭 _)), Category.comp_id _⟩

-- Localizing the identity mark classifier gives the attached interval, never the old category.
example :
    let V := equivalences.{0,0}
    let U := V.functorCategory Rank
    let F := (colim : (Rank ⥤ Cat.{0,0}) ⥤ Cat.{0,0}) ⋙ V.Q
    letI := hasPointwise (C := Cat.{0,0}) (J := Rank) isTerminalTop V V.Q
    let T := (F.totalLeftDerived U.Q U).obj (U.Q.obj (Charts.standard invert).diagram)
    Nonempty (T ≅ V.Q.obj interval) ∧ ¬ Nonempty (T ≅ V.Q.obj arrow) := singleton_targets

end
end LeanFormalizations.TerminalDerivedColimitTests
