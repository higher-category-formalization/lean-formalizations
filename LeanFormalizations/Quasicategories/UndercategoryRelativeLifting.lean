module

public import LeanFormalizations.Quasicategories.UndercategoryRelativeComparison
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic

/-!
# Lifting against the relative undercategory comparison

Lifting against the joined pushout gives lifting against the relative
comparison. For an inner-anodyne inclusion and an inner fibration this
gives the transfer in the proof of HTT Proposition 2.1.2.1.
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

/-- To lift against the relative undercategory comparison over a fixed
diagram, it suffices to fill the ambient squares with that diagram. -/
theorem hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout_of_hasLift
    {A B K L X Y Q : SSet.{u}} (j : A ⟶ B) (k : K ⟶ L) (p : L ⟶ X)
    (q : X ⟶ Y)
    {s : simplicialJoin L A ⟶ Q} {t : simplicialJoin K B ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 A))
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ j)) s t)
    {v : Q ⟶ simplicialJoin L B}
    (hs : s ≫ v = simplicialJoinBifunctor.map (𝟙 L ×ₘ j))
    (ht : t ≫ v = simplicialJoinBifunctor.map (k ×ₘ 𝟙 B))
    (hLift : ∀ {d c} (sq : CommSq d v q c),
      simplicialJoinInl L A ≫ s ≫ d = p → sq.HasLift) :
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
  have hDiagram : simplicialJoinInl L A ≫ s ≫ d = p := by
    rw [po.inl_desc a b agree]
    exact Under.w af
  let : sqX.HasLift := hLift sqX hDiagram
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

/-- Lifting against the map from the joined pushout gives lifting against
the relative undercategory comparison. -/
theorem hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout_of_hasLiftingProperty
    {A B K L X Y Q : SSet.{u}} (j : A ⟶ B) (k : K ⟶ L) (p : L ⟶ X)
    (q : X ⟶ Y)
    {s : simplicialJoin L A ⟶ Q} {t : simplicialJoin K B ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 A))
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ j)) s t)
    {v : Q ⟶ simplicialJoin L B}
    (hs : s ≫ v = simplicialJoinBifunctor.map (𝟙 L ×ₘ j))
    (ht : t ≫ v = simplicialJoinBifunctor.map (k ×ₘ 𝟙 B))
    (hLift : HasLiftingProperty v q) :
    HasLiftingProperty j (joinExtensionsRelativeComparison k p q) :=
  hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout_of_hasLift
    j k p q po hs ht (fun sq _ ↦ hLift.sq_hasLift sq)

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
    HasLiftingProperty j (joinExtensionsRelativeComparison k p q) :=
  hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout_of_hasLiftingProperty
    j k p q po hs ht (hv _ ((SSet.innerFibration_iff q).1 inferInstance))

/-- A lift against the relative undercategory comparison at the diagram
carried by an ambient square gives a lift of that square. -/
theorem hasLift_of_joinExtensionsRelativeComparison
    {A B K L X Y Q : SSet.{u}} (j : A ⟶ B) (k : K ⟶ L) (q : X ⟶ Y)
    {s : simplicialJoin L A ⟶ Q} {t : simplicialJoin K B ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 A))
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ j)) s t)
    {v : Q ⟶ simplicialJoin L B}
    (hs : s ≫ v = simplicialJoinBifunctor.map (𝟙 L ×ₘ j))
    (ht : t ≫ v = simplicialJoinBifunctor.map (k ×ₘ 𝟙 B))
    {d : Q ⟶ X} {c : simplicialJoin L B ⟶ Y} (sq : CommSq d v q c)
    (h : HasLiftingProperty j
      (joinExtensionsRelativeComparison k (simplicialJoinInl L A ≫ s ≫ d) q)) :
    sq.HasLift := by
  let a := s ≫ d
  let b := t ≫ d
  have hab : simplicialJoinBifunctor.map (k ×ₘ 𝟙 A) ≫ a =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ b := by
    dsimp only [a, b]
    rw [← Category.assoc, ← Category.assoc, po.w]
  have haq : simplicialJoinBifunctor.map (𝟙 L ×ₘ j) ≫ c = a ≫ q := by
    rw [← hs, Category.assoc, ← sq.w, ← Category.assoc]
  have hbq : simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ≫ c = b ≫ q := by
    rw [← ht, Category.assoc, ← sq.w, ← Category.assoc]
  let p := simplicialJoinInl L A ≫ a
  have hpK : simplicialJoinInl K B ≫ b = k ≫ p := by
    calc
      simplicialJoinInl K B ≫ b =
          simplicialJoinInl K A ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ b := by
        rw [← Category.assoc (simplicialJoinInl K A), simplicialJoinInl_naturality, Category.id_comp]
      _ = simplicialJoinInl K A ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 A) ≫ a := by
        rw [hab]
      _ = k ≫ p := by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  have hpY : simplicialJoinInl L B ≫ c = p ≫ q := by
    calc
      simplicialJoinInl L B ≫ c =
          simplicialJoinInl L A ≫ simplicialJoinBifunctor.map (𝟙 L ×ₘ j) ≫ c := by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
      _ = p ≫ q := by rw [haq, ← Category.assoc]
  let adjL := simplicialJoinUnderLeftAdjunction L
  let adjK := simplicialJoinUnderLeftAdjunction K
  let af : (simplicialJoinUnderLeft L).obj A ⟶ Under.mk p := Under.homMk a rfl
  let bf : (simplicialJoinUnderLeft K).obj B ⟶ Under.mk (k ≫ p) := Under.homMk b hpK
  let cf : (simplicialJoinUnderLeft L).obj B ⟶ Under.mk (p ≫ q) := Under.homMk c hpY
  let fa : A ⟶ joinExtensions p := adjL.homEquiv A (Under.mk p) af
  let gb : B ⟶ joinExtensions (k ≫ p) := adjK.homEquiv B (Under.mk (k ≫ p)) bf
  let gc : B ⟶ joinExtensions (p ≫ q) := adjL.homEquiv B (Under.mk (p ≫ q)) cf
  have condition : gb ≫ joinExtensionsPostcomp (k ≫ p) q ≫ (joinExtensionsAssocIso k p q).hom =
      gc ≫ joinExtensionsRestrict k (p ≫ q) := by
    rw [← Category.assoc gb]
    let bfq := bf ≫ joinExtensionsPostcompUnder (k ≫ p) q
    have hm : (Under.homMk bfq.right ((Under.w bfq).trans (Category.assoc k p q)) :
        (simplicialJoinUnderLeft K).obj B ⟶ Under.mk (k ≫ p ≫ q)) =
        restrictJoinUnderLeft k (p ≫ q) cf :=
      Under.UnderMorphism.ext hbq.symm
    exact (congrArg (fun f : B ⟶ joinExtensions ((k ≫ p) ≫ q) ↦
        f ≫ (joinExtensionsAssocIso k p q).hom)
      (joinExtensionsPostcomp_homEquiv (k ≫ p) q bf)).trans
      ((joinExtensionsAssocIso_homEquiv k p q bfq).trans
        ((congrArg (adjK.homEquiv B (Under.mk (k ≫ p ≫ q))) hm).trans
          (joinExtensionsRestrict_homEquiv k (p ≫ q) cf).symm))
  let g := pullback.lift gb gc condition
  have hfst : g ≫ pullback.fst _ _ = gb := pullback.lift_fst _ _ _
  have hsnd : g ≫ pullback.snd _ _ = gc := pullback.lift_snd _ _ _
  let r := joinExtensionsRelativeComparison k p q
  have comm : fa ≫ r = j ≫ g := by
    apply pullback.hom_ext
    · rw [Category.assoc fa, joinExtensionsRelativeComparison_fst, Category.assoc j, hfst]
      exact (joinExtensionsRestrict_homEquiv k p af).trans
        ((congrArg (adjK.homEquiv A (Under.mk (k ≫ p)))
          (Under.UnderMorphism.ext hab)).trans (adjK.homEquiv_naturality_left j bf))
    · rw [Category.assoc fa, joinExtensionsRelativeComparison_snd, Category.assoc j, hsnd]
      exact (joinExtensionsPostcomp_homEquiv p q af).trans
        ((congrArg (adjL.homEquiv A (Under.mk (p ≫ q)))
          (Under.UnderMorphism.ext haq.symm)).trans (adjL.homEquiv_naturality_left j cf))
  let rsq : CommSq fa j r g := ⟨comm⟩
  let : rsq.HasLift := h.sq_hasLift rsq
  let m := (adjL.homEquiv B (Under.mk p)).symm rsq.lift
  have hm : adjL.homEquiv B (Under.mk p) m = rsq.lift :=
    (adjL.homEquiv B (Under.mk p)).apply_symm_apply _
  have hA : (simplicialJoinUnderLeft L).map j ≫ m = af := by
    apply (adjL.homEquiv A (Under.mk p)).injective
    rw [adjL.homEquiv_naturality_left, hm]
    exact rsq.fac_left
  have hB : restrictJoinUnderLeft k p m = bf := by
    apply (adjK.homEquiv B (Under.mk (k ≫ p))).injective
    rw [← joinExtensionsRestrict_homEquiv, hm]
    change rsq.lift ≫ joinExtensionsRestrict k p = gb
    rw [← joinExtensionsRelativeComparison_fst (q := q)]
    change rsq.lift ≫ r ≫ pullback.fst _ _ = gb
    rw [← Category.assoc rsq.lift, rsq.fac_right]
    exact hfst
  have hC : m ≫ joinExtensionsPostcompUnder p q = cf := by
    apply (adjL.homEquiv B (Under.mk (p ≫ q))).injective
    rw [← joinExtensionsPostcomp_homEquiv, hm]
    change rsq.lift ≫ joinExtensionsPostcomp p q = gc
    rw [← joinExtensionsRelativeComparison_snd (k := k)]
    change rsq.lift ≫ r ≫ pullback.snd _ _ = gc
    rw [← Category.assoc rsq.lift, rsq.fac_right]
    exact hsnd
  let ell : simplicialJoin L B ⟶ X := m.right
  refine CommSq.HasLift.mk' ⟨ell, ?_, congrArg Under.Hom.right hC⟩
  apply po.hom_ext
  · rw [← Category.assoc s, hs]
    exact congrArg Under.Hom.right hA
  · rw [← Category.assoc t, ht]
    exact congrArg Under.Hom.right hB

/-- If all relative undercategory comparisons across the fixed diagram map
lift against the free map, the joined pushout lifts against the ambient map. -/
theorem hasLiftingProperty_of_joinExtensionsRelativeComparison
    {A B K L X Y Q : SSet.{u}} (j : A ⟶ B) (k : K ⟶ L) (q : X ⟶ Y)
    {s : simplicialJoin L A ⟶ Q} {t : simplicialJoin K B ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 A))
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ j)) s t)
    {v : Q ⟶ simplicialJoin L B}
    (hs : s ≫ v = simplicialJoinBifunctor.map (𝟙 L ×ₘ j))
    (ht : t ≫ v = simplicialJoinBifunctor.map (k ×ₘ 𝟙 B))
    (h : ∀ p : L ⟶ X, HasLiftingProperty j (joinExtensionsRelativeComparison k p q)) :
    HasLiftingProperty v q :=
  ⟨fun sq ↦ hasLift_of_joinExtensionsRelativeComparison j k q po hs ht sq (h _)⟩

end LeanFormalizations.Quasicategories
