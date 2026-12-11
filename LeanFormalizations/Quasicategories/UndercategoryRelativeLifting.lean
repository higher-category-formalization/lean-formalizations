module

public import LeanFormalizations.Quasicategories.UndercategoryRelativeComparison
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic

/-!
# Lifting against the relative undercategory comparison

An inner-anodyne inclusion of the joined pushout gives a lift in the
relative comparison under an inner fibration, as in the proof of HTT
Proposition 2.1.2.1.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

private theorem joinExtensionsAssocIso_homEquiv {K L X Y U : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y)
    (a : (simplicialJoinUnderLeft K).obj U ⟶ Under.mk ((k ≫ p) ≫ q)) :
    (simplicialJoinUnderLeftAdjunction K).homEquiv U (Under.mk ((k ≫ p) ≫ q)) a ≫
        (joinExtensionsAssocIso k p q).hom =
      (simplicialJoinUnderLeftAdjunction K).homEquiv U (Under.mk (k ≫ p ≫ q))
        (Under.homMk a.right ((Under.w a).trans (Category.assoc k p q))) := by
  let e : Under.mk ((k ≫ p) ≫ q) ⟶ Under.mk (k ≫ p ≫ q) :=
    Under.homMk (𝟙 Y) (by
      change ((k ≫ p) ≫ q) ≫ 𝟙 Y = k ≫ p ≫ q
      rw [Category.comp_id, Category.assoc])
  have h := ((simplicialJoinUnderLeftAdjunction K).homEquiv_naturality_right a e).symm
  change (simplicialJoinUnderLeftAdjunction K).homEquiv U _ a ≫
      (joinExtensionsAssocIso k p q).hom =
    (simplicialJoinUnderLeftAdjunction K).homEquiv U _ (a ≫ e) at h
  rw [h]
  exact congrArg ((simplicialJoinUnderLeftAdjunction K).homEquiv U (Under.mk (k ≫ p ≫ q)))
    (Under.UnderMorphism.ext (Category.comp_id a.right))

/-- An inner-anodyne map from the joined pushout gives lifting against the
relative undercategory comparison for an inner fibration. -/
theorem hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout
    {A B K L X Y Q : SSet.{u}} (j : A ⟶ B) (k : K ⟶ L) (p : L ⟶ X)
    (q : X ⟶ Y) [SSet.InnerFibration q]
    {s : simplicialJoin L A ⟶ Q} {t : simplicialJoin K B ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 A))
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ j)) s t)
    {v : Q ⟶ simplicialJoin L B}
    (hs : s ≫ v = simplicialJoinBifunctor.map (𝟙 L ×ₘ j))
    (ht : t ≫ v = simplicialJoinBifunctor.map (k ×ₘ 𝟙 B))
    (hv : SSet.innerAnodyneExtensions v) :
    HasLiftingProperty j (joinExtensionsRelativeComparison k p q) := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  let adjL := simplicialJoinUnderLeftAdjunction L
  let adjK := simplicialJoinUnderLeftAdjunction K
  let af := (adjL.homEquiv A (Under.mk p)).symm f
  let bf := (adjK.homEquiv B (Under.mk (k ≫ p))).symm (g ≫ pullback.fst _ _)
  let cf := (adjL.homEquiv B (Under.mk (p ≫ q))).symm (g ≫ pullback.snd _ _)
  have ha : adjL.homEquiv A (Under.mk p) af = f :=
    (adjL.homEquiv A (Under.mk p)).apply_symm_apply f
  have hb : adjK.homEquiv B (Under.mk (k ≫ p)) bf = g ≫ pullback.fst _ _ :=
    (adjK.homEquiv B (Under.mk (k ≫ p))).apply_symm_apply _
  have hc : adjL.homEquiv B (Under.mk (p ≫ q)) cf = g ≫ pullback.snd _ _ :=
    (adjL.homEquiv B (Under.mk (p ≫ q))).apply_symm_apply _
  have hfst : f ≫ joinExtensionsRestrict k p = j ≫ g ≫ pullback.fst _ _ := by
    rw [← joinExtensionsRelativeComparison_fst (k := k) (p := p) (q := q),
      ← Category.assoc, sq.w, Category.assoc]
  have hsnd : f ≫ joinExtensionsPostcomp p q = j ≫ g ≫ pullback.snd _ _ := by
    rw [← joinExtensionsRelativeComparison_snd (k := k) (p := p) (q := q),
      ← Category.assoc, sq.w, Category.assoc]
  have hagree : restrictJoinUnderLeft k p af = (simplicialJoinUnderLeft K).map j ≫ bf := by
    apply (adjK.homEquiv A (Under.mk (k ≫ p))).injective
    rw [← joinExtensionsRestrict_homEquiv, adjK.homEquiv_naturality_left, ha, hb]
    exact hfst
  have hleft : af ≫ joinExtensionsPostcompUnder p q =
      (simplicialJoinUnderLeft L).map j ≫ cf := by
    apply (adjL.homEquiv A (Under.mk (p ≫ q))).injective
    rw [← joinExtensionsPostcomp_homEquiv, adjL.homEquiv_naturality_left, ha, hc]
    exact hsnd
  let bfq := bf ≫ joinExtensionsPostcompUnder (k ≫ p) q
  have hright :
      (Under.homMk bfq.right ((Under.w bfq).trans (Category.assoc k p q)) :
        (simplicialJoinUnderLeft K).obj B ⟶ Under.mk (k ≫ p ≫ q)) =
      restrictJoinUnderLeft k (p ≫ q) cf := by
    apply (adjK.homEquiv B (Under.mk (k ≫ p ≫ q))).injective
    rw [← joinExtensionsAssocIso_homEquiv, ← joinExtensionsRestrict_homEquiv]
    change adjK.homEquiv B _ (bf ≫ joinExtensionsPostcompUnder (k ≫ p) q) ≫
      (joinExtensionsAssocIso k p q).hom = _
    rw [← joinExtensionsPostcomp_homEquiv, hb, hc]
    exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm))
  let a : simplicialJoin L A ⟶ X := af.right
  let b : simplicialJoin K B ⟶ X := bf.right
  let c : simplicialJoin L B ⟶ Y := cf.right
  have agree : simplicialJoinBifunctor.map (k ×ₘ 𝟙 A) ≫ a =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ b :=
    congrArg Under.Hom.right hagree
  have ea : simplicialJoinBifunctor.map (𝟙 L ×ₘ j) ≫ c = a ≫ q :=
    (congrArg Under.Hom.right hleft).symm
  have eb : simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ≫ c = b ≫ q :=
    (congrArg Under.Hom.right hright).symm
  let d := po.desc a b agree
  have hcq : d ≫ q = v ≫ c := by
    apply po.hom_ext
    · rw [← Category.assoc, po.inl_desc, ← Category.assoc, hs, ea]
    · rw [← Category.assoc, po.inr_desc, ← Category.assoc, ht, eb]
  let sqX : CommSq d v q c := ⟨hcq⟩
  have hLift : HasLiftingProperty v q := hv _ ((SSet.innerFibration_iff _).1 inferInstance)
  let : sqX.HasLift := hLift.sq_hasLift sqX
  let l := sqX.lift
  have hl : simplicialJoinBifunctor.map (𝟙 L ×ₘ j) ≫ l = a := by
    rw [← hs, Category.assoc, sqX.fac_left]
    exact po.inl_desc a b agree
  have hr : simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ≫ l = b := by
    rw [← ht, Category.assoc, sqX.fac_left]
    exact po.inr_desc a b agree
  have hp : simplicialJoinInl L B ≫ l = p := by
    have hn := simplicialJoinInl_naturality (𝟙 L) j
    rw [Category.id_comp] at hn
    rw [← hn, Category.assoc, hl]
    exact Under.w af
  let fill : (simplicialJoinUnderLeft L).obj B ⟶ Under.mk p := Under.homMk l hp
  have htop : (simplicialJoinUnderLeft L).map j ≫ fill = af :=
    Under.UnderMorphism.ext hl
  have hres : restrictJoinUnderLeft k p fill = bf := Under.UnderMorphism.ext hr
  have hpost : fill ≫ joinExtensionsPostcompUnder p q = cf :=
    Under.UnderMorphism.ext sqX.fac_right
  let m : B ⟶ joinExtensions p := adjL.homEquiv B (Under.mk p) fill
  refine CommSq.HasLift.mk' ⟨m, ?_, ?_⟩
  · exact (adjL.homEquiv_naturality_left j fill).symm.trans
      ((congrArg (adjL.homEquiv A (Under.mk p)) htop).trans ha)
  · apply pullback.hom_ext
    · rw [Category.assoc m, joinExtensionsRelativeComparison_fst]
      exact (joinExtensionsRestrict_homEquiv k p fill).trans
        ((congrArg (adjK.homEquiv B (Under.mk (k ≫ p))) hres).trans hb)
    · rw [Category.assoc m, joinExtensionsRelativeComparison_snd]
      exact (joinExtensionsPostcomp_homEquiv p q fill).trans
        ((congrArg (adjL.homEquiv B (Under.mk (p ≫ q))) hpost).trans hc)

end LeanFormalizations.Quasicategories
