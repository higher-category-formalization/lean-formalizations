module

public import LeanFormalizations.Quasicategories.SimplicialJoinPushouts
public import LeanFormalizations.Quasicategories.SimplicialJoinUnit

import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.WithTerminal.Cone

/-!
# Colimits of joins in the undercategory

The two join functors under a fixed simplicial set preserve small colimits as in
HTT Remark 1.2.8.2. Adjoining an initial object to the indexing category gives a
connected shape. If the augmented diagram has an initial value at that object,
one can extend and restrict colimiting cocones without changing their points.
-/

public section

open CategoryTheory Limits
open scoped Simplicial

universe u v w

namespace LeanFormalizations.Quasicategories

noncomputable section

section AdjoinedInitial

variable {C D J : Type*} [Category* C] [Category* D] [Category* J]

@[implicit_reducible]
private def extendCocone (H : WithInitial J ⥤ C) (c : Cocone (WithInitial.incl ⋙ H))
    (hi : IsInitial (H.obj .star)) : Cocone H where
  pt := c.pt
  ι.app
    | .star => hi.to c.pt
    | .of j => c.ι.app j
  ι.naturality
    | .star, _, _ => hi.hom_ext _ _
    | .of _, .star, f => (WithInitial.false_of_to_star f).elim
    | .of _, .of _, f => c.ι.naturality (WithInitial.down f)

private def extendIsColimit {H : WithInitial J ⥤ C} {c : Cocone (WithInitial.incl ⋙ H)}
    (hc : IsColimit c) (hi : IsInitial (H.obj .star)) : IsColimit (extendCocone H c hi) where
  desc s := hc.desc (s.whisker WithInitial.incl)
  fac _s
    | .star => hi.hom_ext _ _
    | .of j => hc.fac _ j
  uniq s m hm := hc.uniq (s.whisker WithInitial.incl) m (fun j ↦ hm (.of j))

private def restrictIsColimit {H : WithInitial J ⥤ C} {c : Cocone H} (hc : IsColimit c)
    (hi : IsInitial (H.obj .star)) : IsColimit (c.whisker WithInitial.incl) where
  desc s := hc.desc (extendCocone H s hi)
  fac _s j := hc.fac _ (.of j)
  uniq s m hm := hc.uniq (extendCocone H s hi) m
    (fun | .star => hi.hom_ext _ _ | .of j => hm j)

set_option backward.isDefEq.respectTransparency false in
private theorem preservesColimitsOfShape_of_withInitial [HasInitial C] (F : C ⥤ D)
    (hi : IsInitial (F.obj (⊥_ C))) [PreservesColimitsOfShape (WithInitial J) F] :
    PreservesColimitsOfShape J F where
  preservesColimit {G} := ⟨fun {c} hc ↦ ⟨by
    let H := WithInitial.lift G (fun j ↦ initial.to (G.obj j))
      (fun _ _ _ ↦ initialIsInitial.hom_ext _ _)
    have hC : IsColimit (extendCocone H c initialIsInitial) :=
      extendIsColimit (H := H) (c := c) hc initialIsInitial
    exact restrictIsColimit (isColimitOfPreserves F hC) hi⟩⟩

end AdjoinedInitial

private theorem smallWithInitial (J : Type v) [Small.{u} J] : Small.{u} (WithInitial J) := by
  let f : WithInitial J → Option (Shrink.{u} J)
    | .of j => some (equivShrink J j)
    | .star => none
  apply small_of_injective (f := f)
  intro a b h
  cases a <;> cases b <;> simp_all [f]

/-- The join with a fixed left factor preserves small colimits in its undercategory. -/
theorem simplicialJoinUnderLeft_preservesColimitsOfShape (K : SSet.{u}) (J : Type v)
    [Category.{w} J] [Small.{u} J] :
    PreservesColimitsOfShape J (simplicialJoinUnderLeft K) := by
  let := smallWithInitial.{u} J
  let := isConnected_of_hasInitial (WithInitial J)
  let := simplicialJoinLeft_preservesConnectedColimits (WithInitial J) K
  let : PreservesColimitsOfShape (WithInitial J) (simplicialJoinUnderLeft K) :=
    preservesColimitsOfShape_of_reflects_of_preserves _ (Under.forget K)
  let e := @asIso _ _ _ _ (simplicialJoinInl K (⊥_ SSet.{u})) (isIso_simplicialJoinInl_initial K)
  exact preservesColimitsOfShape_of_withInitial _ <|
    (Under.mkIdInitial (X := K)).ofIso (Under.isoMk e (Category.id_comp _))

/-- The join with a fixed right factor preserves small colimits in its undercategory. -/
theorem simplicialJoinUnderRight_preservesColimitsOfShape (K : SSet.{u}) (J : Type v)
    [Category.{w} J] [Small.{u} J] :
    PreservesColimitsOfShape J (simplicialJoinUnderRight K) := by
  let := smallWithInitial.{u} J
  let := isConnected_of_hasInitial (WithInitial J)
  let := simplicialJoinRight_preservesConnectedColimits (WithInitial J) K
  let : PreservesColimitsOfShape (WithInitial J) (simplicialJoinUnderRight K) :=
    preservesColimitsOfShape_of_reflects_of_preserves _ (Under.forget K)
  let e := @asIso _ _ _ _ (simplicialJoinInr (⊥_ SSet.{u}) K) (isIso_simplicialJoinInr_initial K)
  exact preservesColimitsOfShape_of_withInitial _ <|
    (Under.mkIdInitial (X := K)).ofIso (Under.isoMk e (Category.id_comp _))

example (K : SSet.{u}) : PreservesColimitsOfShape (Discrete PEmpty.{1}) (simplicialJoinUnderLeft K) :=
  simplicialJoinUnderLeft_preservesColimitsOfShape K _

example (K : SSet.{u}) : PreservesColimitsOfShape (Discrete PEmpty.{1}) (simplicialJoinUnderRight K) :=
  simplicialJoinUnderRight_preservesColimitsOfShape K _

example : IsColimit ((simplicialJoinUnderLeft (Δ[0] : SSet.{u})).mapCocone
    (colimit.cocone
      (Discrete.functor fun i : Fin 2 ↦ if i = 0 then (Δ[0] : SSet.{u}) else Δ[1]))) := by
  let := simplicialJoinUnderLeft_preservesColimitsOfShape (Δ[0] : SSet.{u}) (Discrete (Fin 2))
  exact isColimitOfPreserves _ (colimit.isColimit _)

end

end LeanFormalizations.Quasicategories
