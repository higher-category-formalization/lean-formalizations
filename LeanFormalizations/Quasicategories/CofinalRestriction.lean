module

public import LeanFormalizations.Quasicategories.Cofinality
public import LeanFormalizations.Quasicategories.LimitCones
public import LeanFormalizations.Quasicategories.LeftAnodyneOvercategoryRestriction
import all LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import all LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Restriction of universal cones and cocones

The one-sided factorization of a cofinal shape map has a trivial fibration
as its second leg. A section of this leg is both left and right anodyne.
This allows restriction in either direction using the actual cone spaces.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

open SSet

public section

variable {C D : SSet.{u}}

private theorem relativeCylinder {p : C ⟶ D} (hp : (monomorphisms SSet.{u}).rlp p)
    (s : D ⟶ C) (hs : s ≫ p = 𝟙 D) :
    ∃ H : C ⊗ Δ[1] ⟶ C, SSet.ι₀ ≫ H = 𝟙 C ∧ SSet.ι₁ ≫ H = p ≫ s ∧
      (s ▷ Δ[1]) ≫ H = fst D Δ[1] ≫ s := by
  let R := Subcomplex.range s
  let pp := Subcomplex.unionProd.pushoutObjObj R (boundary 1)
  let b := boundaryOneFamily (𝟙 C) (p ≫ s)
  let side := fst R.toSSet Δ[1] ≫ R.ι
  have hr : R.ι ≫ p ≫ s = R.ι := by
    apply (cancel_epi (Subcomplex.toRange s)).1
    rw [← Category.assoc, Subcomplex.toRange_ι, ← Category.assoc, hs, Category.id_comp]
  have compat : (R.ι ▷ (∂Δ[1] : SSet.{u})) ≫ b = (R.toSSet ◁ (boundary 1).ι) ≫ side := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, z⟩
    change (if stdSimplex.asOrderHom z.1 0 = 0 then R.ι.app d a
      else (R.ι ≫ p ≫ s).app d a) = R.ι.app d a
    rw [hr, ite_self]
  let top := pp.isPushout.desc b side compat
  have sq : CommSq top pp.ι p (fst C Δ[1] ≫ p) := ⟨by
    apply pp.isPushout.hom_ext
    · rw [← Category.assoc, pp.isPushout.inl_desc, ← Category.assoc pp.inl, pp.inl_ι]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨a, z⟩
      change p.app d (if stdSimplex.asOrderHom z.1 0 = 0 then a else (p ≫ s).app d a) = p.app d a
      split
      · rfl
      · have e : (p ≫ s) ≫ p = p := by rw [Category.assoc, hs, Category.comp_id]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app e d) a
    · rw [← Category.assoc, pp.isPushout.inr_desc, ← Category.assoc pp.inr, pp.inr_ι]
      change (fst R.toSSet Δ[1] ≫ R.ι) ≫ p = (R.ι ▷ Δ[1]) ≫ fst C Δ[1] ≫ p
      rw [Category.assoc, whiskerRight_fst_assoc]⟩
  have hm : Mono pp.ι := inferInstanceAs (Mono (R.unionProd (boundary 1)).ι)
  obtain ⟨fill⟩ := ((hp _ hm).sq_hasLift sq).exists_lift
  let H := fill.l
  have hb : (C ◁ (boundary 1).ι) ≫ H = b := by
    change ((curriedTensor SSet.{u}).obj C).map (boundary 1).ι ≫ fill.l = b
    rw [← pp.inl_ι, Category.assoc, fill.fac_left, pp.isPushout.inl_desc]
  have hside : (R.ι ▷ Δ[1]) ≫ H = side := by
    change ((curriedTensor SSet.{u}).map R.ι).app Δ[1] ≫ fill.l = side
    rw [← pp.inr_ι, Category.assoc, fill.fac_left, pp.isPushout.inr_desc]
  have he (v : Fin 2) :
      lift (𝟙 C) (SSet.const (stdSimplex.obj₀Equiv.symm v)) ≫ H =
        if v = 0 then 𝟙 C else p ≫ s := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    let z : (C ⊗ (∂Δ[1] : SSet.{u})).obj d := (a, boundaryEndpointSimplex v)
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hb d) z).trans
      (boundaryOneFamily_app_endpoint _ _ v a)
  refine ⟨H, he 0, he 1, ?_⟩
  calc
    _ = (Subcomplex.toRange s ▷ Δ[1]) ≫ (R.ι ▷ Δ[1]) ≫ H := by
      rw [← comp_whiskerRight_assoc, Subcomplex.toRange_ι]
    _ = _ := by
      dsimp only [side] at hside
      rw [hside, whiskerRight_fst_assoc, Subcomplex.toRange_ι]

/-- A compatible deformation towards a monomorphism makes it right
anodyne. The homotopy may move points of the subobject. -/
theorem rightAnodyneExtensions_of_deformation (s : D ⟶ C) [Mono s] (p : C ⟶ D)
    (H : C ⊗ Δ[1] ⟶ C) (G : D ⊗ Δ[1] ⟶ D) (h₀ : SSet.ι₀ ≫ H = 𝟙 C)
    (h₁ : SSet.ι₁ ≫ H = p ≫ s) (hrel : (s ▷ Δ[1]) ≫ H = G ≫ s) :
    rightAnodyneExtensions s := by
  have g₀ : SSet.ι₀ ≫ G = 𝟙 D := by
    apply (cancel_mono s).1
    rw [Category.assoc, ← hrel, SSet.ι₀_comp_assoc, h₀, Category.id_comp, Category.comp_id]
  have g₁ : SSet.ι₁ ≫ G = s ≫ p := by
    apply (cancel_mono s).1
    rw [Category.assoc, ← hrel, SSet.ι₁_comp_assoc, h₁, Category.assoc]
  have hd (X : SSet.{u}) : X ◁ stdSimplex.δ (0 : Fin 2) = fst X Δ[0] ≫ SSet.ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  intro A B q hq
  constructor
  intro a b sq
  let d := stdSimplex.δ.{u} (0 : Fin 2)
  let pp := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) s d
  let top := fst C Δ[0] ≫ p ≫ a
  let side := G ≫ a
  have compat : (s ▷ Δ[0]) ≫ top = (D ◁ d) ≫ side := by
    dsimp only [top, side, d]
    rw [whiskerRight_fst_assoc, hd, Category.assoc, ← Category.assoc SSet.ι₁, g₁, Category.assoc]
  let u := pp.isPushout.desc top side compat
  have h : CommSq u pp.ι q (H ≫ b) := ⟨by
    apply pp.isPushout.hom_ext
    · rw [← Category.assoc, pp.isPushout.inl_desc, ← Category.assoc pp.inl, pp.inl_ι]
      change (fst C Δ[0] ≫ p ≫ a) ≫ q = C ◁ stdSimplex.δ (0 : Fin 2) ≫ H ≫ b
      rw [hd, Category.assoc, Category.assoc, sq.w, Category.assoc, ← Category.assoc SSet.ι₁,
        h₁, Category.assoc]
    · rw [← Category.assoc, pp.isPushout.inr_desc, ← Category.assoc pp.inr, pp.inr_ι]
      change (G ≫ a) ≫ q = (s ▷ Δ[1]) ≫ H ≫ b
      rw [Category.assoc, sq.w, ← Category.assoc (s ▷ Δ[1]), hrel, Category.assoc]⟩
  have liftable := rightAnodyneExtensions_cartesianPushoutProduct
    rightAnodyneExtensions_terminalEndpoint pp q hq
  obtain ⟨F⟩ := (liftable.sq_hasLift h).exists_lift
  have hside : (s ▷ Δ[1]) ≫ F.l = side := by
    rw [← show pp.inr ≫ pp.ι = s ▷ Δ[1] from pp.inr_ι, Category.assoc, F.fac_left,
      pp.isPushout.inr_desc]
  refine ⟨⟨⟨SSet.ι₀ ≫ F.l, ?_, ?_⟩⟩⟩
  · rw [← SSet.ι₀_comp_assoc, hside]
    dsimp only [side]
    rw [← Category.assoc, g₀, Category.id_comp]
  · rw [Category.assoc, F.fac_right, ← Category.assoc, h₀, Category.id_comp]

/-- A section of a trivial fibration lifts against every right fibration.
Keep the homotopy fixed on the entire section. -/
theorem rightAnodyneExtensions_of_section {p : C ⟶ D} (hp : (monomorphisms SSet.{u}).rlp p)
    (s : D ⟶ C) (hs : s ≫ p = 𝟙 D) : rightAnodyneExtensions s := by
  have : Mono s := mono_of_mono_fac hs
  obtain ⟨H, h₀, h₁, hrel⟩ := relativeCylinder hp s hs
  exact rightAnodyneExtensions_of_deformation s p H (fst D Δ[1]) h₀ h₁ hrel

/-- Dual section lemma obtained by reversing the simplicial direction. -/
theorem leftAnodyneExtensions_of_section {p : C ⟶ D} (hp : (monomorphisms SSet.{u}).rlp p)
    (s : D ⟶ C) (hs : s ≫ p = 𝟙 D) : leftAnodyneExtensions s := by
  apply (leftAnodyneExtensions_iff_op_rightAnodyneExtensions _).2
  exact rightAnodyneExtensions_of_section ((rlp_monomorphisms_op_iff p).2 hp) _
    (by rw [← Functor.map_comp, hs, SSet.opFunctor.map_id])

private def fillsAt (v : ∀ n : ℕ, (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)
    (X : SSet.{u}) (x : X _⦋0⦌) : Prop :=
  ∀ (n : ℕ) (f : (∂Δ[n + 1] : SSet.{u}) ⟶ X),
    f.app (op ⦋0⦌) (v n) = x → ∃ g : Δ[n + 1] ⟶ X, ∂Δ[n + 1].ι ≫ g = f

private theorem fillsAt_iff (v : ∀ n : ℕ, (∂Δ[n + 1] : SSet.{u}) _⦋0⦌)
    {p : C ⟶ D} (hp : (monomorphisms SSet.{u}).rlp p) (x : C _⦋0⦌) :
    fillsAt v C x ↔ fillsAt v D (p.app (op ⦋0⦌) x) := by
  constructor
  · intro h n f hf
    let i := SSet.yonedaEquiv.symm (v n)
    have sq : CommSq (SSet.yonedaEquiv.symm x) i p f := ⟨by
      apply SSet.yonedaEquiv.injective
      simp only [i, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hf]⟩
    obtain ⟨L⟩ := ((hp i (stdSimplex.isTerminalObj₀.mono_from i)).sq_hasLift sq).exists_lift
    have e := congrArg SSet.yonedaEquiv L.fac_left
    simp only [i, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at e
    obtain ⟨g, hg⟩ := h n L.l e
    exact ⟨g ≫ p, by rw [← Category.assoc, hg, L.fac_right]⟩
  · intro h n f hf
    obtain ⟨g, hg⟩ := h n (f ≫ p) (congrArg (p.app (op ⦋0⦌)) hf)
    have sq : CommSq f (boundary (n + 1)).ι p g := ⟨hg.symm⟩
    obtain ⟨L⟩ := ((hp _ (monomorphisms.infer_property _)).sq_hasLift sq).exists_lift
    exact ⟨L.l, L.fac_left⟩

variable {X : SSet.{u}} [SSet.Quasicategory X]

private theorem colimitOfRightAnodyne {f : C ⟶ D} (hf : rightAnodyneExtensions f)
    (p : D ⟶ X) (c : (joinExtensions p) _⦋0⦌) :
    IsColimitCocone p c ↔ IsColimitCocone (f ≫ p) ((joinExtensionsRestrict f p).app _ c) := by
  unfold IsColimitCocone
  rw [isInitial_iff_boundary, isInitial_iff_boundary]
  exact fillsAt_iff boundaryFirstVertex
    (rlp_monomorphisms_joinExtensionsRestrict_of_rightAnodyne f hf p) c

private theorem limitOfLeftAnodyne {f : C ⟶ D} (hf : leftAnodyneExtensions f)
    (p : D ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) :
    IsLimitCone p c ↔ IsLimitCone (f ≫ p) ((leftJoinExtensionsRestrict f p).app _ c) :=
  fillsAt_iff boundaryLastVertex
    (rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne f hf p) c

omit [SSet.Quasicategory X] in
private theorem colimitCongr {p q : D ⟶ X} (h : p = q)
    (c : (joinExtensions p) _⦋0⦌) (d : (joinExtensions q) _⦋0⦌) (hc : c.right = d.right) :
    IsColimitCocone p c ↔ IsColimitCocone q d := by
  subst q
  rw [show c = d from Under.UnderMorphism.ext hc]

omit [SSet.Quasicategory X] in
private theorem colimitComp {A : SSet.{u}} (i : A ⟶ C) (f : C ⟶ D)
    (p : D ⟶ X) (c : (joinExtensions p) _⦋0⦌) :
    IsColimitCocone (i ≫ f ≫ p)
      ((joinExtensionsRestrict i (f ≫ p)).app _ ((joinExtensionsRestrict f p).app _ c)) ↔
    IsColimitCocone ((i ≫ f) ≫ p) ((joinExtensionsRestrict (i ≫ f) p).app _ c) := by
  apply colimitCongr (Category.assoc i f p).symm
  let T := (Δ[0] : SSet.{u})
  let r : simplicialJoin D Δ[0] ⟶ X := c.right
  change simplicialJoinBifunctor.map (i ×ₘ 𝟙 T) ≫
    simplicialJoinBifunctor.map (f ×ₘ 𝟙 T) ≫ r =
      simplicialJoinBifunctor.map ((i ≫ f) ×ₘ 𝟙 T) ≫ r
  rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]

private theorem colimitOfTrivial {f : C ⟶ D} (hf : (monomorphisms SSet.{u}).rlp f)
    (p : D ⟶ X) (c : (joinExtensions p) _⦋0⦌) :
    IsColimitCocone p c ↔ IsColimitCocone (f ≫ p) ((joinExtensionsRestrict f p).app _ c) := by
  obtain ⟨s, _, hs, _⟩ := exists_coherentSection_of_rlp_monomorphisms hf
  symm
  refine (colimitOfRightAnodyne (rightAnodyneExtensions_of_section hf s hs) _ _).trans
    ((colimitComp s f p c).trans ?_)
  generalize s ≫ f = g at hs ⊢
  subst g
  apply colimitCongr (Category.id_comp _)
  let r : simplicialJoin D Δ[0] ⟶ X := c.right
  change simplicialJoinBifunctor.map (𝟙 (D, Δ[0])) ≫ r = r
  rw [simplicialJoinBifunctor.map_id, Category.id_comp]

/-- Restriction along a right-cofinal map preserves and reflects the
universal property of a given colimit cocone in any quasicategory. -/
theorem IsRightCofinal.isColimitCocone_iff {f : C ⟶ D} (hf : IsRightCofinal f)
    (p : D ⟶ X) (c : (joinExtensions p) _⦋0⦌) :
    IsColimitCocone p c ↔ IsColimitCocone (f ≫ p) ((joinExtensionsRestrict f p).app _ c) := by
  let F := factorizationData rightAnodyneExtensions rightFibrations f
  have ht := (isRightCofinal_iff_rlp_rightFactor f F).1 hf
  have h := (colimitOfTrivial ht p c).trans
    ((colimitOfRightAnodyne F.hi _ _).trans (colimitComp F.i F.p p c))
  rw [F.fac] at h
  exact h

omit [SSet.Quasicategory X] in
private theorem limitCongr {p q : D ⟶ X} (h : p = q)
    (c : (leftJoinExtensions p) _⦋0⦌) (d : (leftJoinExtensions q) _⦋0⦌) (hc : c.right = d.right) :
    IsLimitCone p c ↔ IsLimitCone q d := by
  subst q
  rw [show c = d from Under.UnderMorphism.ext hc]

omit [SSet.Quasicategory X] in
private theorem limitComp {A : SSet.{u}} (i : A ⟶ C) (f : C ⟶ D)
    (p : D ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) :
    IsLimitCone (i ≫ f ≫ p)
      ((leftJoinExtensionsRestrict i (f ≫ p)).app _ ((leftJoinExtensionsRestrict f p).app _ c)) ↔
    IsLimitCone ((i ≫ f) ≫ p) ((leftJoinExtensionsRestrict (i ≫ f) p).app _ c) := by
  apply limitCongr (Category.assoc i f p).symm
  let T := (Δ[0] : SSet.{u})
  let r : simplicialJoin Δ[0] D ⟶ X := c.right
  change simplicialJoinBifunctor.map (𝟙 T ×ₘ i) ≫
    simplicialJoinBifunctor.map (𝟙 T ×ₘ f) ≫ r =
      simplicialJoinBifunctor.map (𝟙 T ×ₘ (i ≫ f)) ≫ r
  rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]

private theorem limitOfTrivial {f : C ⟶ D} (hf : (monomorphisms SSet.{u}).rlp f)
    (p : D ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) :
    IsLimitCone p c ↔ IsLimitCone (f ≫ p) ((leftJoinExtensionsRestrict f p).app _ c) := by
  obtain ⟨s, _, hs, _⟩ := exists_coherentSection_of_rlp_monomorphisms hf
  symm
  refine (limitOfLeftAnodyne (leftAnodyneExtensions_of_section hf s hs) _ _).trans
    ((limitComp s f p c).trans ?_)
  generalize s ≫ f = g at hs ⊢
  subst g
  apply limitCongr (Category.id_comp _)
  let r : simplicialJoin Δ[0] D ⟶ X := c.right
  change simplicialJoinBifunctor.map (𝟙 (Δ[0], D)) ≫ r = r
  rw [simplicialJoinBifunctor.map_id, Category.id_comp]

/-- Restriction along a left-cofinal map preserves and reflects the
universal property of a given limit cone in any quasicategory. -/
theorem IsLeftCofinal.isLimitCone_iff {f : C ⟶ D} (hf : IsLeftCofinal f)
    (p : D ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) :
    IsLimitCone p c ↔ IsLimitCone (f ≫ p) ((leftJoinExtensionsRestrict f p).app _ c) := by
  let F := factorizationData leftAnodyneExtensions leftFibrations f
  have ht := (isLeftCofinal_iff_rlp_leftFactor f F).1 hf
  have h := (limitOfTrivial ht p c).trans
    ((limitOfLeftAnodyne F.hi _ _).trans (limitComp F.i F.p p c))
  rw [F.fac] at h
  exact h

end

end LeanFormalizations.Quasicategories
