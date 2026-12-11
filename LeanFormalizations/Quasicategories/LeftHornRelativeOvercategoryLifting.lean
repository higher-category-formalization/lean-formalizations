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

/-- Reassociating the fixed diagram changes the join extension only by transporting
its compatibility proof along associativity. -/
theorem leftJoinExtensionsAssocIso_homEquiv {K L X Y U : SSet.{u}}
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

/-- If all relative overcategory comparisons across the fixed diagram map
lift against the free map, the joined pushout lifts against the ambient map. -/
theorem hasLiftingProperty_of_leftJoinExtensionsRelativeComparison
    {A B K L X Y Q : SSet.{u}} (j : A ⟶ B) (k : K ⟶ L) (q : X ⟶ Y)
    {s : simplicialJoin A L ⟶ Q} {t : simplicialJoin B K ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ k))
      (simplicialJoinBifunctor.map (j ×ₘ 𝟙 K)) s t)
    {v : Q ⟶ simplicialJoin B L}
    (hs : s ≫ v = simplicialJoinBifunctor.map (j ×ₘ 𝟙 L))
    (ht : t ≫ v = simplicialJoinBifunctor.map (𝟙 B ×ₘ k))
    (h : ∀ p : L ⟶ X, HasLiftingProperty j (leftJoinExtensionsRelativeComparison k p q)) :
    HasLiftingProperty v q := by
  refine ⟨fun {d c} sq ↦ ?_⟩
  let a := s ≫ d
  let b := t ≫ d
  have hab : simplicialJoinBifunctor.map (𝟙 A ×ₘ k) ≫ a =
      simplicialJoinBifunctor.map (j ×ₘ 𝟙 K) ≫ b := by
    dsimp only [a, b]
    rw [← Category.assoc, ← Category.assoc, po.w]
  have haq : simplicialJoinBifunctor.map (j ×ₘ 𝟙 L) ≫ c = a ≫ q := by
    rw [← hs, Category.assoc, ← sq.w, ← Category.assoc]
  have hbq : simplicialJoinBifunctor.map (𝟙 B ×ₘ k) ≫ c = b ≫ q := by
    rw [← ht, Category.assoc, ← sq.w, ← Category.assoc]
  let p := simplicialJoinInr A L ≫ a
  have hpK : simplicialJoinInr B K ≫ b = k ≫ p := by
    calc
      simplicialJoinInr B K ≫ b =
          simplicialJoinInr A K ≫ simplicialJoinBifunctor.map (j ×ₘ 𝟙 K) ≫ b := by
        rw [← Category.assoc (simplicialJoinInr A K), simplicialJoinInr_naturality, Category.id_comp]
      _ = simplicialJoinInr A K ≫ simplicialJoinBifunctor.map (𝟙 A ×ₘ k) ≫ a := by
        rw [hab]
      _ = k ≫ p := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
  have hpY : simplicialJoinInr B L ≫ c = p ≫ q := by
    calc
      simplicialJoinInr B L ≫ c =
          simplicialJoinInr A L ≫ simplicialJoinBifunctor.map (j ×ₘ 𝟙 L) ≫ c := by
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]
      _ = p ≫ q := by rw [haq, ← Category.assoc]
  let adjL := simplicialJoinUnderRightAdjunction L
  let adjK := simplicialJoinUnderRightAdjunction K
  let af : (simplicialJoinUnderRight L).obj A ⟶ Under.mk p := Under.homMk a rfl
  let bf : (simplicialJoinUnderRight K).obj B ⟶ Under.mk (k ≫ p) := Under.homMk b hpK
  let cf : (simplicialJoinUnderRight L).obj B ⟶ Under.mk (p ≫ q) := Under.homMk c hpY
  let fa : A ⟶ leftJoinExtensions p := adjL.homEquiv A (Under.mk p) af
  let gb : B ⟶ leftJoinExtensions (k ≫ p) := adjK.homEquiv B (Under.mk (k ≫ p)) bf
  let gc : B ⟶ leftJoinExtensions (p ≫ q) := adjL.homEquiv B (Under.mk (p ≫ q)) cf
  have condition : gb ≫ leftJoinExtensionsPostcomp (k ≫ p) q ≫ (leftJoinExtensionsAssocIso k p q).hom =
      gc ≫ leftJoinExtensionsRestrict k (p ≫ q) := by
    rw [← Category.assoc gb]
    let bfq := bf ≫ Under.homMk (V := Under.mk ((k ≫ p) ≫ q)) q rfl
    have hm : (Under.homMk bfq.right ((Under.w bfq).trans (Category.assoc k p q)) :
        (simplicialJoinUnderRight K).obj B ⟶ Under.mk (k ≫ p ≫ q)) =
        restrictJoinUnderRight k (p ≫ q) cf :=
      Under.UnderMorphism.ext hbq.symm
    exact (congrArg (fun f : B ⟶ leftJoinExtensions ((k ≫ p) ≫ q) ↦
        f ≫ (leftJoinExtensionsAssocIso k p q).hom)
      (leftJoinExtensionsPostcomp_homEquiv (k ≫ p) q bf)).trans
      ((leftJoinExtensionsAssocIso_homEquiv k p q bfq).trans
        ((congrArg (adjK.homEquiv B (Under.mk (k ≫ p ≫ q))) hm).trans
          (leftJoinExtensionsRestrict_homEquiv k (p ≫ q) cf).symm))
  let g := pullback.lift gb gc condition
  have hfst : g ≫ pullback.fst _ _ = gb := pullback.lift_fst _ _ _
  have hsnd : g ≫ pullback.snd _ _ = gc := pullback.lift_snd _ _ _
  let r := leftJoinExtensionsRelativeComparison k p q
  have comm : fa ≫ r = j ≫ g := by
    apply pullback.hom_ext
    · rw [Category.assoc fa, leftJoinExtensionsRelativeComparison_fst, Category.assoc j, hfst]
      exact (leftJoinExtensionsRestrict_homEquiv k p af).trans
        ((congrArg (adjK.homEquiv A (Under.mk (k ≫ p)))
          (Under.UnderMorphism.ext hab)).trans (adjK.homEquiv_naturality_left j bf))
    · rw [Category.assoc fa, leftJoinExtensionsRelativeComparison_snd, Category.assoc j, hsnd]
      exact (leftJoinExtensionsPostcomp_homEquiv p q af).trans
        ((congrArg (adjL.homEquiv A (Under.mk (p ≫ q)))
          (Under.UnderMorphism.ext haq.symm)).trans (adjL.homEquiv_naturality_left j cf))
  let rsq : CommSq fa j r g := ⟨comm⟩
  let : rsq.HasLift := (h p).sq_hasLift rsq
  let m := (adjL.homEquiv B (Under.mk p)).symm rsq.lift
  have hm : adjL.homEquiv B (Under.mk p) m = rsq.lift :=
    (adjL.homEquiv B (Under.mk p)).apply_symm_apply _
  have hA : (simplicialJoinUnderRight L).map j ≫ m = af := by
    apply (adjL.homEquiv A (Under.mk p)).injective
    rw [adjL.homEquiv_naturality_left, hm]
    exact rsq.fac_left
  have hB : restrictJoinUnderRight k p m = bf := by
    apply (adjK.homEquiv B (Under.mk (k ≫ p))).injective
    rw [← leftJoinExtensionsRestrict_homEquiv, hm]
    change rsq.lift ≫ leftJoinExtensionsRestrict k p = gb
    rw [← leftJoinExtensionsRelativeComparison_fst (q := q)]
    change rsq.lift ≫ r ≫ pullback.fst _ _ = gb
    rw [← Category.assoc rsq.lift, rsq.fac_right]
    exact hfst
  have hC : m ≫ Under.homMk (V := Under.mk (p ≫ q)) q rfl = cf := by
    apply (adjL.homEquiv B (Under.mk (p ≫ q))).injective
    rw [← leftJoinExtensionsPostcomp_homEquiv, hm]
    change rsq.lift ≫ leftJoinExtensionsPostcomp p q = gc
    rw [← leftJoinExtensionsRelativeComparison_snd (k := k)]
    change rsq.lift ≫ r ≫ pullback.snd _ _ = gc
    rw [← Category.assoc rsq.lift, rsq.fac_right]
    exact hsnd
  let ell : simplicialJoin B L ⟶ X := m.right
  refine CommSq.HasLift.mk' ⟨ell, ?_, congrArg Under.Hom.right hC⟩
  apply po.hom_ext
  · rw [← Category.assoc s, hs]
    exact congrArg Under.Hom.right hA
  · rw [← Category.assoc t, ht]
    exact congrArg Under.Hom.right hB

/-- The canonical map from the joined span of a monomorphism and a
left horn in the right factor is inner anodyne. -/
theorem innerAnodyneExtensions_of_isPushout_join_leftHorn
    {A B Q : SSet.{u}} (j : A ⟶ B) [Mono j] {n : ℕ} (i : Fin (n + 2))
    (hi : i < Fin.last (n + 1))
    {s : simplicialJoin A Δ[n + 1] ⟶ Q} {t : simplicialJoin B Λ[n + 1, i] ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ (SSet.horn (n + 1) i).ι))
      (simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Λ[n + 1, i] : SSet.{u}))) s t)
    {v : Q ⟶ simplicialJoin B Δ[n + 1]}
    (hs : s ≫ v = simplicialJoinBifunctor.map (j ×ₘ 𝟙 (Δ[n + 1] : SSet.{u})))
    (ht : t ≫ v = simplicialJoinBifunctor.map (𝟙 B ×ₘ (SSet.horn (n + 1) i).ι)) :
    SSet.innerAnodyneExtensions v := by
  intro X Y q hq
  let : SSet.InnerFibration q := (SSet.innerFibration_iff q).2 hq
  exact hasLiftingProperty_of_leftJoinExtensionsRelativeComparison j _ q po hs ht
    (fun p ↦ rlp_monomorphisms_leftJoinExtensionsRelativeComparison_horn q i hi p j inferInstance)

end LeanFormalizations.Quasicategories
