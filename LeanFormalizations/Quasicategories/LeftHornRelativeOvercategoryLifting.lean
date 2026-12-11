module

public import LeanFormalizations.Quasicategories.OvercategoryRelativeComparison
public import LeanFormalizations.Quasicategories.StandardBoundaryHornJoinPushout
public import LeanFormalizations.Quasicategories.ZeroBoundaryHornJoinPushout
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Lifting against the relative overcategory comparison

A lift across the joined pushout gives a lift against the relative
comparison, as in the proof of HTT Proposition 2.1.2.1. For restriction
along a left horn, the standard boundary–horn pushouts reduce the problem
along any simplicial monomorphism to the ambient inner fibration.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private theorem leftJoinExtensionsAssocIso_homEquiv {K L X Y U : SSet.{u}}
    (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y)
    (a : (simplicialJoinUnderRight K).obj U ⟶ Under.mk ((k ≫ p) ≫ q)) :
    (simplicialJoinUnderRightAdjunction K).homEquiv U (Under.mk ((k ≫ p) ≫ q)) a ≫
        (leftJoinExtensionsAssocIso k p q).hom =
      (simplicialJoinUnderRightAdjunction K).homEquiv U (Under.mk (k ≫ p ≫ q))
        (Under.homMk a.right ((Under.w a).trans (Category.assoc k p q))) := by
  let e : Under.mk ((k ≫ p) ≫ q) ⟶ Under.mk (k ≫ p ≫ q) :=
    Under.homMk (𝟙 Y) (by
      change ((k ≫ p) ≫ q) ≫ 𝟙 Y = k ≫ p ≫ q
      rw [Category.comp_id, Category.assoc])
  have h := ((simplicialJoinUnderRightAdjunction K).homEquiv_naturality_right a e).symm
  change (simplicialJoinUnderRightAdjunction K).homEquiv U _ a ≫
      (leftJoinExtensionsAssocIso k p q).hom =
    (simplicialJoinUnderRightAdjunction K).homEquiv U _ (a ≫ e) at h
  rw [h]
  exact congrArg ((simplicialJoinUnderRightAdjunction K).homEquiv U (Under.mk (k ≫ p ≫ q)))
    (Under.UnderMorphism.ext (Category.comp_id a.right))

/-- Lifting against the map from the joined pushout gives lifting against
the relative overcategory comparison. -/
theorem hasLiftingProperty_leftJoinExtensionsRelativeComparison_of_isPushout
    {A B K L X Y Q : SSet.{u}} (j : A ⟶ B) (k : K ⟶ L) (p : L ⟶ X)
    (q : X ⟶ Y)
    {s : simplicialJoin A L ⟶ Q} {t : simplicialJoin B K ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ k))
      (simplicialJoinBifunctor.map (j ×ₘ 𝟙 K)) s t)
    {v : Q ⟶ simplicialJoin B L}
    (hs : s ≫ v = simplicialJoinBifunctor.map (j ×ₘ 𝟙 L))
    (ht : t ≫ v = simplicialJoinBifunctor.map (𝟙 B ×ₘ k))
    (hLift : HasLiftingProperty v q) :
    HasLiftingProperty j (leftJoinExtensionsRelativeComparison k p q) := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  let adjL := simplicialJoinUnderRightAdjunction L
  let adjK := simplicialJoinUnderRightAdjunction K
  let af := (adjL.homEquiv A (Under.mk p)).symm f
  let bf := (adjK.homEquiv B (Under.mk (k ≫ p))).symm (g ≫ pullback.fst _ _)
  let cf := (adjL.homEquiv B (Under.mk (p ≫ q))).symm (g ≫ pullback.snd _ _)
  have ha : adjL.homEquiv A (Under.mk p) af = f :=
    (adjL.homEquiv A (Under.mk p)).apply_symm_apply f
  have hb : adjK.homEquiv B (Under.mk (k ≫ p)) bf = g ≫ pullback.fst _ _ :=
    (adjK.homEquiv B (Under.mk (k ≫ p))).apply_symm_apply _
  have hc : adjL.homEquiv B (Under.mk (p ≫ q)) cf = g ≫ pullback.snd _ _ :=
    (adjL.homEquiv B (Under.mk (p ≫ q))).apply_symm_apply _
  have hfst : f ≫ leftJoinExtensionsRestrict k p = j ≫ g ≫ pullback.fst _ _ := by
    rw [← leftJoinExtensionsRelativeComparison_fst (k := k) (p := p) (q := q),
      ← Category.assoc, sq.w, Category.assoc]
  have hsnd : f ≫ leftJoinExtensionsPostcomp p q = j ≫ g ≫ pullback.snd _ _ := by
    rw [← leftJoinExtensionsRelativeComparison_snd (k := k) (p := p) (q := q),
      ← Category.assoc, sq.w, Category.assoc]
  have hagree : restrictJoinUnderRight k p af = (simplicialJoinUnderRight K).map j ≫ bf := by
    apply (adjK.homEquiv A (Under.mk (k ≫ p))).injective
    rw [← leftJoinExtensionsRestrict_homEquiv, adjK.homEquiv_naturality_left, ha, hb]
    exact hfst
  have hleft : af ≫ Under.homMk (V := Under.mk (p ≫ q)) q rfl =
      (simplicialJoinUnderRight L).map j ≫ cf := by
    apply (adjL.homEquiv A (Under.mk (p ≫ q))).injective
    rw [← leftJoinExtensionsPostcomp_homEquiv, adjL.homEquiv_naturality_left, ha, hc]
    exact hsnd
  let bfq := bf ≫ Under.homMk (V := Under.mk ((k ≫ p) ≫ q)) q rfl
  have hright :
      (Under.homMk bfq.right ((Under.w bfq).trans (Category.assoc k p q)) :
        (simplicialJoinUnderRight K).obj B ⟶ Under.mk (k ≫ p ≫ q)) =
      restrictJoinUnderRight k (p ≫ q) cf := by
    apply (adjK.homEquiv B (Under.mk (k ≫ p ≫ q))).injective
    rw [← leftJoinExtensionsAssocIso_homEquiv, ← leftJoinExtensionsRestrict_homEquiv]
    change adjK.homEquiv B _ (bf ≫ Under.homMk (V := Under.mk ((k ≫ p) ≫ q)) q rfl) ≫
      (leftJoinExtensionsAssocIso k p q).hom = _
    rw [← leftJoinExtensionsPostcomp_homEquiv, hb, hc]
    exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
      ((congrArg (g ≫ ·) pullback.condition).trans (Category.assoc _ _ _).symm))
  let a : simplicialJoin A L ⟶ X := af.right
  let b : simplicialJoin B K ⟶ X := bf.right
  let c : simplicialJoin B L ⟶ Y := cf.right
  have agree : simplicialJoinBifunctor.map (𝟙 A ×ₘ k) ≫ a =
      simplicialJoinBifunctor.map (j ×ₘ 𝟙 K) ≫ b :=
    congrArg Under.Hom.right hagree
  have ea : simplicialJoinBifunctor.map (j ×ₘ 𝟙 L) ≫ c = a ≫ q :=
    (congrArg Under.Hom.right hleft).symm
  have eb : simplicialJoinBifunctor.map (𝟙 B ×ₘ k) ≫ c = b ≫ q :=
    (congrArg Under.Hom.right hright).symm
  let d := po.desc a b agree
  have hcq : d ≫ q = v ≫ c := by
    apply po.hom_ext
    · rw [← Category.assoc, po.inl_desc, ← Category.assoc, hs, ea]
    · rw [← Category.assoc, po.inr_desc, ← Category.assoc, ht, eb]
  let sqX : CommSq d v q c := ⟨hcq⟩
  let : sqX.HasLift := hLift.sq_hasLift sqX
  let l := sqX.lift
  have hl : simplicialJoinBifunctor.map (j ×ₘ 𝟙 L) ≫ l = a := by
    rw [← hs, Category.assoc, sqX.fac_left]
    exact po.inl_desc a b agree
  have hr : simplicialJoinBifunctor.map (𝟙 B ×ₘ k) ≫ l = b := by
    rw [← ht, Category.assoc, sqX.fac_left]
    exact po.inr_desc a b agree
  have hp : simplicialJoinInr B L ≫ l = p := by
    have hn := simplicialJoinInr_naturality j (𝟙 L)
    rw [Category.id_comp] at hn
    rw [← hn, Category.assoc, hl]
    exact Under.w af
  let fill : (simplicialJoinUnderRight L).obj B ⟶ Under.mk p := Under.homMk l hp
  have htop : (simplicialJoinUnderRight L).map j ≫ fill = af :=
    Under.UnderMorphism.ext hl
  have hres : restrictJoinUnderRight k p fill = bf := Under.UnderMorphism.ext hr
  have hpost : fill ≫ Under.homMk (V := Under.mk (p ≫ q)) q rfl = cf :=
    Under.UnderMorphism.ext sqX.fac_right
  let m : B ⟶ leftJoinExtensions p := adjL.homEquiv B (Under.mk p) fill
  refine CommSq.HasLift.mk' ⟨m, ?_, ?_⟩
  · exact (adjL.homEquiv_naturality_left j fill).symm.trans
      ((congrArg (adjL.homEquiv A (Under.mk p)) htop).trans ha)
  · apply pullback.hom_ext
    · rw [Category.assoc m, leftJoinExtensionsRelativeComparison_fst]
      exact (leftJoinExtensionsRestrict_homEquiv k p fill).trans
        ((congrArg (adjK.homEquiv B (Under.mk (k ≫ p))) hres).trans hb)
    · rw [Category.assoc m, leftJoinExtensionsRelativeComparison_snd]
      exact (leftJoinExtensionsPostcomp_homEquiv p q fill).trans
        ((congrArg (adjL.homEquiv B (Under.mk (p ≫ q))) hpost).trans hc)

/-- Against an inner fibration, the relative overcategory comparison across
a left horn has the right lifting property against all simplicial monomorphisms. -/
theorem rlp_monomorphisms_leftJoinExtensionsRelativeComparison_horn
    {X Y : SSet.{u}} (q : X ⟶ Y) [SSet.InnerFibration q] {n : ℕ} (i : Fin (n + 2))
    (hi : i < Fin.last (n + 1)) (p : (Δ[n + 1] : SSet.{u}) ⟶ X) :
    (monomorphisms SSet.{u}).rlp
      (leftJoinExtensionsRelativeComparison (SSet.horn (n + 1) i).ι p q) := by
  have hq := (SSet.innerFibration_iff q).1 inferInstance
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  cases m with
  | zero =>
    let e := prefixPointJoinStdIso.{u} (n + 1)
    let v := (SSet.horn (n + 2) i.succ).ι ≫ e.inv
    refine hasLiftingProperty_leftJoinExtensionsRelativeComparison_of_isPushout _ _ p q
      (zeroBoundaryHornJoin_isPushout i).flip (v := v) ?_ ?_
      (zeroBoundaryHornJoin_innerAnodyne i hi _ hq)
    · dsimp only [v, e]
      rw [← Category.assoc, zeroBoundaryJoinToHorn_comp_inclusion, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    · dsimp only [v, e]
      rw [← Category.assoc, prefixPointJoinHornToHorn_ι, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
  | succ m =>
    let e := standardBoundaryHornJoinIso.{u} m n
    let v := (SSet.horn (m + n + 3) (standardBoundaryHornJoinIndex (m := m) i)).ι ≫ e.inv
    refine hasLiftingProperty_leftJoinExtensionsRelativeComparison_of_isPushout _ _ p q
      (standardBoundaryHornJoin_isPushout (m := m) i) (v := v) ?_ ?_
      (standardBoundaryHornJoin_innerAnodyne (m := m) i hi _ hq)
    · dsimp only [v, e]
      rw [← Category.assoc, standardBoundaryJoinToHorn_comp_inclusion, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]
    · dsimp only [v, e]
      rw [← Category.assoc, standardHornJoinToHorn_comp_inclusion, Category.assoc,
        Iso.hom_inv_id, Category.comp_id]

end LeanFormalizations.Quasicategories
