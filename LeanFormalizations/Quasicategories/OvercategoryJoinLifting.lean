module

public import LeanFormalizations.Quasicategories.OvercategoryRestriction
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic

/-!
# Lifting against overcategory restriction

The join–slice adjunction turns a lifting problem for restriction of a
diagram into extension across the pushout of two joined maps. This is
the overcategory form of the lifting argument in HTT §2.1.2.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

/-- An inner-anodyne map from the pushout of the joined span gives lifts
against the corresponding overcategory restriction in a quasicategory. -/
theorem hasLiftingProperty_leftJoinExtensionsRestrict_of_isPushout
    {A B K L X Q : SSet.{u}} [SSet.Quasicategory X] (j : A ⟶ B) (k : K ⟶ L)
    (p : L ⟶ X) {s : simplicialJoin A L ⟶ Q} {t : simplicialJoin B K ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ k))
      (simplicialJoinBifunctor.map (j ×ₘ 𝟙 K)) s t)
    {q : Q ⟶ simplicialJoin B L}
    (hs : s ≫ q = simplicialJoinBifunctor.map (j ×ₘ 𝟙 L))
    (ht : t ≫ q = simplicialJoinBifunctor.map (𝟙 B ×ₘ k))
    (hanodyne : SSet.innerAnodyneExtensions q) :
    HasLiftingProperty j (leftJoinExtensionsRestrict k p) := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  let pL := Under.mk p
  let pK := Under.mk (k ≫ p)
  let adjL := simplicialJoinUnderRightAdjunction L
  let adjK := simplicialJoinUnderRightAdjunction K
  let fJoin := (adjL.homEquiv A pL).symm f
  let gJoin := (adjK.homEquiv B pK).symm g
  have hf : adjL.homEquiv A pL fJoin = f := (adjL.homEquiv A pL).apply_symm_apply f
  have hg : adjK.homEquiv B pK gJoin = g := (adjK.homEquiv B pK).apply_symm_apply g
  have agreeUnder : restrictJoinUnderRight k p fJoin =
      (simplicialJoinUnderRight K).map j ≫ gJoin := by
    apply (adjK.homEquiv A pK).injective
    have hr := leftJoinExtensionsRestrict_homEquiv k p fJoin
    change adjL.homEquiv A pL fJoin ≫ leftJoinExtensionsRestrict k p =
      adjK.homEquiv A pK (restrictJoinUnderRight k p fJoin) at hr
    rw [← hr, adjK.homEquiv_naturality_left, hf, hg]
    exact sq.w
  let a : simplicialJoin A L ⟶ X := fJoin.right
  let b : simplicialJoin B K ⟶ X := gJoin.right
  have agree : simplicialJoinBifunctor.map (𝟙 A ×ₘ k) ≫ a =
      simplicialJoinBifunctor.map (j ×ₘ 𝟙 K) ≫ b :=
    congrArg (fun v : (simplicialJoinUnderRight K).obj A ⟶ pK ↦ v.right) agreeUnder
  let d := po.desc a b agree
  let sqX : CommSq d q (terminal.from X) (terminal.from _) := ⟨terminalIsTerminal.hom_ext _ _⟩
  have hLift : HasLiftingProperty q (terminal.from X) :=
    hanodyne _ ((SSet.innerFibration_iff _).1 inferInstance)
  let : sqX.HasLift := hLift.sq_hasLift sqX
  let l := sqX.lift
  have hq : q ≫ l = d := sqX.fac_left
  have hl : simplicialJoinBifunctor.map (j ×ₘ 𝟙 L) ≫ l = a := by
    rw [← hs, Category.assoc, hq]
    exact po.inl_desc a b agree
  have hr : simplicialJoinBifunctor.map (𝟙 B ×ₘ k) ≫ l = b := by
    rw [← ht, Category.assoc, hq]
    exact po.inr_desc a b agree
  have hp : simplicialJoinInr B L ≫ l = p := by
    have hn := simplicialJoinInr_naturality j (𝟙 L)
    rw [Category.id_comp] at hn
    rw [← hn, Category.assoc, hl]
    exact Under.w fJoin
  let fill : (simplicialJoinUnderRight L).obj B ⟶ pL := Under.homMk l hp
  have htop : (simplicialJoinUnderRight L).map j ≫ fill = fJoin :=
    Under.UnderMorphism.ext hl
  have hbottom : restrictJoinUnderRight k p fill = gJoin :=
    Under.UnderMorphism.ext hr
  refine CommSq.HasLift.mk' ⟨adjL.homEquiv B pL fill, ?_, ?_⟩
  · exact (adjL.homEquiv_naturality_left j fill).symm.trans
      ((congrArg (adjL.homEquiv A pL) htop).trans hf)
  · exact (leftJoinExtensionsRestrict_homEquiv k p fill).trans
      ((congrArg (adjK.homEquiv B pK) hbottom).trans hg)

end LeanFormalizations.Quasicategories
