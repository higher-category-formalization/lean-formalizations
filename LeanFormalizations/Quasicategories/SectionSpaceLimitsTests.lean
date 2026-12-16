module

import LeanFormalizations.Quasicategories.SectionSpaceLimits

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd lift lift_fst)
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.SectionSpaceLimitsTests

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev P := (Δ[0] : SSet.{0})

-- The empty colimit over any base tests the absence of a connectedness hypothesis.
example {X S : SSet.{0}} (p : X ⟶ S) :
    IsLimit ((sectionSpaceFunctor p).mapCone (asEmptyCocone (⊥_ (Over S))).op) :=
  isLimit_sectionSpaceFunctor p initialIsInitial

private def endpoints : Discrete Bool ⥤ Over I :=
  Discrete.functor fun b ↦ Over.mk (SSet.stdSimplex.δ (if b then 0 else 1 : Fin 2) : P ⟶ I)

private abbrev p : I ⊗ I ⟶ I := fst I I

-- Over the final vertex the second coordinate varies with the parameter.
-- Over the initial vertex it is constant.
private def family (j : Discrete Bool) : (endpoints.obj j).left ⊗ I ⟶ I ⊗ I :=
  lift (fst _ _ ≫ (endpoints.obj j).hom)
    (if j.as then snd _ _ else SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))

private def sections : Cone (endpoints.op ⋙ sectionSpaceFunctor p) where
  pt := I
  π :=
    { app := fun j ↦ (sectionSpaceHomEquiv p (endpoints.obj j.unop).hom I).symm
        ⟨family j.unop, by unfold family p; rw [lift_fst]⟩
      naturality := by
        intro j k f
        have e : j = k := congrArg (fun b : Bool ↦ op (Discrete.mk b))
          (Discrete.eq_of_hom f.unop).symm
        subst k
        have : f = 𝟙 j := Subsingleton.elim _ _
        subst f
        simp
        erw [Category.id_comp] }

private abbrev L := isLimit_sectionSpaceFunctor p (colimit.isColimit endpoints)

-- Check the actual uncurried family on each leg of the disconnected colimit.
example (j : Discrete Bool) :
    (colimit.ι endpoints j).left ▷ I ≫
      (sectionSpaceHomEquiv p (colimit endpoints).hom I (L.lift sections)).val = family j := by
  have h : L.lift sections ≫ (sectionSpaceFunctor p).map (colimit.ι endpoints j).op =
      sections.π.app (op j) := L.fac sections (op j)
  erw [← sectionSpaceHomEquiv_comp_map p (colimit.ι endpoints j), h]
  change ((sectionSpaceHomEquiv p (endpoints.obj j).hom I)
    ((sectionSpaceHomEquiv p (endpoints.obj j).hom I).symm _)).val = _
  rw [Equiv.apply_symm_apply]

-- Project the target to the base, before or after restricting the shape.
example (j : Discrete Bool) :
    (sectionSpaceFunctor p).map (colimit.ι endpoints j).op ≫
      sectionSpacePostcompose p (𝟙 I) p (Category.comp_id p) (endpoints.obj j).hom =
    sectionSpacePostcompose p (𝟙 I) p (Category.comp_id p) (colimit endpoints).hom ≫
      (sectionSpaceFunctor (𝟙 I)).map (colimit.ι endpoints j).op :=
  (sectionSpacePostcomposeNatTrans p (𝟙 I) p (Category.comp_id p)).naturality
    (colimit.ι endpoints j).op

#print axioms sectionSpaceFunctor
#print axioms sectionSpaceHomEquiv_comp_map
#print axioms sectionSpacePostcomposeNatTrans
#print axioms isLimit_sectionSpaceFunctor

end

end LeanFormalizations.Quasicategories.SectionSpaceLimitsTests
