module

public import Mathlib.AlgebraicTopology.SimplicialSet.Subdivision
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Finset.Sort

/-!
# Subdivision of the nerve of a poset

The subdivision of a poset nerve is the nerve of its nonempty finite chains, ordered by
inclusion. In the pointwise left Kan extension defining subdivision, a flag in a standard
simplex maps to its direct image in the poset. This gives the comparison of
[Kerodon, Example 3.3.3.18](https://kerodon.net/tag/00YM).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite PartialOrder
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev Chains := PartOrd.nonemptyFiniteChainsFunctor
private abbrev Nerve := PartOrd.nerveFunctor
private abbrev OrdinalPoset (n : SimplexCategory) := SimplexCategory.toPartOrd.{u}.obj n

private def nerveSimplex {n : SimplexCategory} {P : PartOrd.{u}} (f : OrdinalPoset n ⟶ P) :
    SSet.stdSimplex.obj n ⟶ Nerve.obj P :=
  (SSet.stdSimplex.isoNerve n.len).hom ≫ Nerve.map f

private def simplexOrderMap {n : SimplexCategory} {P : PartOrd.{u}}
    (σ : SSet.stdSimplex.obj n ⟶ Nerve.obj P) : OrdinalPoset n ⟶ P :=
  PartOrd.ofHom
    { toFun := fun i => (SSet.yonedaEquiv σ).obj i.down
      monotone' := fun _ _ h => leOfHom ((SSet.yonedaEquiv σ).map (homOfLE h)) }

private theorem simplexOrderMap_nerveSimplex {n : SimplexCategory} {P : PartOrd.{u}}
    (f : OrdinalPoset n ⟶ P) : simplexOrderMap (nerveSimplex f) = f := by
  apply PartOrd.hom_ext
  apply OrderHom.ext
  funext i
  rfl

private theorem nerveSimplex_simplexOrderMap {n : SimplexCategory} {P : PartOrd.{u}}
    (σ : SSet.stdSimplex.obj n ⟶ Nerve.obj P) : nerveSimplex (simplexOrderMap σ) = σ := by
  apply SSet.yonedaEquiv.injective
  refine ComposableArrows.ext (fun i => rfl) ?_
  intros
  apply Subsingleton.elim

/-- Every simplex of a poset nerve is induced by an order map from its ordinal. -/
theorem exists_orderMap_of_nerveSimplex {n : SimplexCategory} {P : PartOrd.{u}}
    (σ : SSet.stdSimplex.obj n ⟶ PartOrd.nerveFunctor.obj P) :
    ∃ f : SimplexCategory.toPartOrd.{u}.obj n ⟶ P,
      (SSet.stdSimplex.isoNerve n.len).hom ≫ PartOrd.nerveFunctor.map f = σ :=
  ⟨simplexOrderMap σ, nerveSimplex_simplexOrderMap σ⟩

private theorem simplexOrderMap_pre {n m : SimplexCategory} {P : PartOrd.{u}}
    (θ : n ⟶ m) (σ : SSet.stdSimplex.obj m ⟶ Nerve.obj P) :
    simplexOrderMap (SSet.stdSimplex.map θ ≫ σ) =
      SimplexCategory.toPartOrd.map θ ≫ simplexOrderMap σ := by
  apply PartOrd.hom_ext
  apply OrderHom.ext
  funext i
  exact congrArg (fun (x : ComposableArrows P n.len) => x.obj i.down)
    (SSet.yonedaEquiv_naturality θ σ).symm

private theorem simplexOrderMap_post {n : SimplexCategory} {P Q : PartOrd.{u}}
    (σ : SSet.stdSimplex.obj n ⟶ Nerve.obj P) (f : P ⟶ Q) :
    simplexOrderMap (σ ≫ Nerve.map f) = simplexOrderMap σ ≫ f := by
  apply PartOrd.hom_ext
  apply OrderHom.ext
  funext i
  rfl

private abbrev Simplices (P : PartOrd.{u}) :=
  CostructuredArrow SSet.stdSimplex (Nerve.obj P)

private abbrev subdivisionDiagram (P : PartOrd.{u}) : Simplices P ⥤ SSet.{u} :=
  CostructuredArrow.proj _ _ ⋙ SimplexCategory.sd

private def chainsCocone (P : PartOrd.{u}) : Cocone (subdivisionDiagram P) where
  pt := Nerve.obj (Chains.obj P)
  ι :=
    { app := fun σ => Nerve.map (Chains.map (simplexOrderMap σ.hom))
      naturality := fun σ τ θ => by
        change Nerve.map (Chains.map (SimplexCategory.toPartOrd.map θ.left)) ≫
            Nerve.map (Chains.map (simplexOrderMap τ.hom)) =
          Nerve.map (Chains.map (simplexOrderMap σ.hom)) ≫ 𝟙 _
        rw [Category.comp_id, ← Functor.map_comp, ← Functor.map_comp,
          ← simplexOrderMap_pre, CostructuredArrow.w] }

private def actualSubdivision (P : PartOrd.{u}) : Cocone (subdivisionDiagram P) :=
  (Functor.LeftExtension.mk SSet.sd SSet.stdSimplex.sdIso.inv).coconeAt (Nerve.obj P)

private def actualSubdivisionIsColimit (P : PartOrd.{u}) :
    IsColimit (actualSubdivision P) :=
  Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension SSet.sd
    SSet.stdSimplex.sdIso.inv (Nerve.obj P)

private def rangeChain {P : PartOrd.{u}} {n : SimplexCategory} (f : OrdinalPoset n ⟶ P) :
    NonemptyFiniteChains P :=
  (show NonemptyFiniteChains (ULift.{u} (Fin (n.len + 1))) from
    { finset := Finset.univ
      nonempty := Finset.univ_nonempty
      comparable := fun _ _ => le_total _ _ }).map f.hom

private theorem mem_rangeChain {P : PartOrd.{u}} {n : SimplexCategory} (f : OrdinalPoset n ⟶ P) (p : P) :
    p ∈ (rangeChain f).finset ↔ p ∈ Set.range f := by
  change p ∈ (rangeChain f).finset ↔ ∃ i, f.hom i = p
  unfold rangeChain
  refine (NonemptyFiniteChains.mem_map_iff _ _ _).trans ?_
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Finset.mem_univ _, hi⟩

private abbrev chainDim {P : PartOrd.{u}} (A : NonemptyFiniteChains P) : SimplexCategory :=
  ⦋A.finset.card - 1⦌

private def enumerateChain {P : PartOrd.{u}} (A : NonemptyFiniteChains P) :
    OrdinalPoset.{u} (chainDim A) ≃o A.finset := by
  classical
  letI : LinearOrder A.finset :=
    { (inferInstance : PartialOrder A.finset) with
      le_total := A.comparable
      toDecidableLE := Classical.decRel _ }
  let e : Fin (chainDim A).len.succ ≃o A.finset :=
    Fintype.orderIsoFinOfCardEq _ (by
      rw [Fintype.card_coe, SimplexCategory.len_mk]
      exact (Nat.sub_add_cancel (Finset.card_pos.mpr A.nonempty)).symm)
  exact ULift.orderIso.trans e

private def chainEmbedding {P : PartOrd.{u}} (A : NonemptyFiniteChains P) :
    OrdinalPoset (chainDim A) ↪o P :=
  (enumerateChain A).toOrderEmbedding.trans (OrderEmbedding.subtype _)

private theorem mem_range_chainEmbedding {P : PartOrd.{u}} (A : NonemptyFiniteChains P) (p : P) :
    p ∈ Set.range (chainEmbedding A) ↔ p ∈ A.finset := by
  constructor
  · rintro ⟨i, rfl⟩
    exact (enumerateChain A i).property
  · intro hp
    exact ⟨(enumerateChain A).symm ⟨p, hp⟩, congrArg Subtype.val ((enumerateChain A).apply_symm_apply _)⟩

private abbrev chainSimplex {P : PartOrd.{u}} (A : NonemptyFiniteChains P) : Simplices P :=
  CostructuredArrow.mk (nerveSimplex (PartOrd.ofHom (chainEmbedding A).toOrderHom))

private def mapIntoChain {P : PartOrd.{u}} {n : SimplexCategory} (f : OrdinalPoset n ⟶ P)
    (A : NonemptyFiniteChains P) (h : ∀ i, f i ∈ A.finset) : n ⟶ chainDim A :=
  SimplexCategory.Hom.mk
    { toFun := fun i => ((enumerateChain A).symm ⟨f ⟨i⟩, h ⟨i⟩⟩).down
      monotone' := fun _ _ hle => (enumerateChain A).symm.monotone (f.hom.monotone hle) }

private theorem mapIntoChain_fac {P : PartOrd.{u}} {n : SimplexCategory} (f : OrdinalPoset n ⟶ P)
    (A : NonemptyFiniteChains P) (h : ∀ i, f i ∈ A.finset) :
    SimplexCategory.toPartOrd.map (mapIntoChain f A h) ≫
      PartOrd.ofHom (chainEmbedding A).toOrderHom = f := by
  apply PartOrd.hom_ext
  apply OrderHom.ext
  funext i
  exact congrArg Subtype.val ((enumerateChain A).apply_symm_apply ⟨f i, h i⟩)

private def pullChain {A P : Type u} [PartialOrder A] [PartialOrder P] (f : A ↪o P)
    (B : NonemptyFiniteChains P) (h : ∀ p ∈ B.finset, p ∈ Set.range f) :
    NonemptyFiniteChains A where
  finset := B.finset.preimage f f.injective.injOn
  nonempty := by
    obtain ⟨p, hp⟩ := B.nonempty
    obtain ⟨a, rfl⟩ := h p hp
    exact ⟨a, Finset.mem_preimage.mpr hp⟩
  comparable a b := by
    rcases B.comparable ⟨_, Finset.mem_preimage.mp a.property⟩
        ⟨_, Finset.mem_preimage.mp b.property⟩ with hab | hba
    · exact Or.inl (f.le_iff_le.mp hab)
    · exact Or.inr (f.le_iff_le.mp hba)

private theorem pullChain_map {A P : Type u} [PartialOrder A] [PartialOrder P] (f : A ↪o P)
    (B : NonemptyFiniteChains P) (h : ∀ p ∈ B.finset, p ∈ Set.range f) :
    (pullChain f B h).map f.toOrderHom = B := by
  ext p
  simp only [NonemptyFiniteChains.mem_map_iff, pullChain, Finset.mem_preimage]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro hp
    obtain ⟨a, rfl⟩ := h p hp
    exact ⟨a, hp, rfl⟩

private def pullFlag {A P : Type u} [PartialOrder A] [PartialOrder P] (f : A ↪o P)
    {d : SimplexCategoryᵒᵖ} (x : (nerve (NonemptyFiniteChains P)).obj d)
    (h : ∀ i p, p ∈ (x.obj i).finset → p ∈ Set.range f) :
    (nerve (NonemptyFiniteChains A)).obj d :=
  (show Fin (d.unop.len + 1) →o NonemptyFiniteChains A from
    { toFun := fun i => pullChain f (x.obj i) (h i)
      monotone' := by
        intro i j hij a ha
        simp only [pullChain, Finset.mem_preimage] at ha ⊢
        exact leOfHom (x.map (homOfLE hij)) ha
    }).monotone.functor

private theorem pullFlag_map {A P : Type u} [PartialOrder A] [PartialOrder P] (f : A ↪o P)
    {d : SimplexCategoryᵒᵖ} (x : (nerve (NonemptyFiniteChains P)).obj d)
    (h : ∀ i p, p ∈ (x.obj i).finset → p ∈ Set.range f) :
    (nerveMap (NonemptyFiniteChains.orderHomMap f.toOrderHom).monotone.functor).app d
      (pullFlag f x h) = x := by
  refine ComposableArrows.ext (fun i => pullChain_map f (x.obj i) (h i)) ?_
  intros
  apply Subsingleton.elim

private theorem simplexOrderMap_injective {n : SimplexCategory} {P : PartOrd.{u}} :
    Function.Injective (simplexOrderMap (P := P) (n := n)) :=
  Function.LeftInverse.injective nerveSimplex_simplexOrderMap

private def toChainSimplex {P : PartOrd.{u}} (σ : Simplices P)
    (A : NonemptyFiniteChains P) (h : ∀ i, (simplexOrderMap σ.hom) i ∈ A.finset) :
    σ ⟶ chainSimplex A :=
  CostructuredArrow.homMk (mapIntoChain (simplexOrderMap σ.hom) A h) (by
    apply simplexOrderMap_injective
    change simplexOrderMap (SSet.stdSimplex.map _ ≫ nerveSimplex _) = _
    erw [simplexOrderMap_pre, simplexOrderMap_nerveSimplex]
    exact mapIntoChain_fac _ _ h)

private def normalizeSimplex {P : PartOrd.{u}} (σ : Simplices P) :
    σ ⟶ chainSimplex (rangeChain (simplexOrderMap σ.hom)) :=
  toChainSimplex σ _ fun i => (mem_rangeChain _ _).mpr ⟨i, rfl⟩

private def chainSimplexHomOfLE {P : PartOrd.{u}} {A B : NonemptyFiniteChains P} (h : A ≤ B) :
    chainSimplex A ⟶ chainSimplex B :=
  toChainSimplex (chainSimplex A) B fun i => by
    change simplexOrderMap (nerveSimplex _) i ∈ B.finset
    erw [simplexOrderMap_nerveSimplex]
    exact h ((mem_range_chainEmbedding A _).mp ⟨i, rfl⟩)

private theorem chainsCocone_chainSimplex {P : PartOrd.{u}} (A : NonemptyFiniteChains P) :
    (chainsCocone P).ι.app (chainSimplex A) =
      nerveMap (NonemptyFiniteChains.orderHomMap (chainEmbedding A).toOrderHom).monotone.functor := by
  change Nerve.map (Chains.map (simplexOrderMap (nerveSimplex _))) = _
  erw [simplexOrderMap_nerveSimplex]
  rfl

private theorem injective_chainLeg {P : PartOrd.{u}} (A : NonemptyFiniteChains P)
    (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((chainsCocone P).ι.app (chainSimplex A) |>.app d) := by
  intro x y h
  rw [chainsCocone_chainSimplex] at h
  refine ComposableArrows.ext (fun i => ?_) ?_
  · apply NonemptyFiniteChains.ext
    classical
    apply Finset.image_injective (chainEmbedding A).injective
    exact congrArg (fun (z : (nerve (NonemptyFiniteChains P)).obj d) => (z.obj i).finset) h
  · intros
    apply Subsingleton.elim

private abbrev subdivisionDiagramAt (P : PartOrd.{u}) (d : SimplexCategoryᵒᵖ) :=
  subdivisionDiagram P ⋙ (evaluation _ _).obj d

private abbrev largestChain {P : PartOrd.{u}} {d : SimplexCategoryᵒᵖ}
    (y : (Nerve.obj (Chains.obj P)).obj d) : NonemptyFiniteChains P :=
  y.obj (Fin.last d.unop.len)

private theorem largestChain_le {P : PartOrd.{u}} {d : SimplexCategoryᵒᵖ}
    (A : NonemptyFiniteChains P) (x : (subdivisionDiagramAt P d).obj (chainSimplex A)) :
    largestChain (((chainsCocone P).ι.app (chainSimplex A)).app d x) ≤ A := by
  intro p hp
  rw [chainsCocone_chainSimplex] at hp
  change p ∈ ((x.obj _).map (chainEmbedding A).toOrderHom).finset at hp
  obtain ⟨i, _, hi⟩ := (NonemptyFiniteChains.mem_map_iff _ _ _).mp hp
  exact (mem_range_chainEmbedding A p).mp ⟨i, hi⟩

private theorem exists_chainLift {P : PartOrd.{u}} {d : SimplexCategoryᵒᵖ}
    (y : (Nerve.obj (Chains.obj P)).obj d) (A : NonemptyFiniteChains P)
    (h : largestChain y ≤ A) :
    ∃ x : (subdivisionDiagramAt P d).obj (chainSimplex A),
      ((chainsCocone P).ι.app (chainSimplex A)).app d x = y := by
  rw [chainsCocone_chainSimplex]
  have hy (i : Fin (d.unop.len + 1)) (p : P) (hp : p ∈ (y.obj i).finset) :
      p ∈ Set.range (chainEmbedding A) :=
    (mem_range_chainEmbedding A p).mpr (h (leOfHom (y.map (homOfLE (Fin.le_last i))) hp))
  exact ⟨pullFlag (chainEmbedding A) y hy, pullFlag_map (chainEmbedding A) y hy⟩

private theorem cocone_naturality_app {P : PartOrd.{u}} {d : SimplexCategoryᵒᵖ}
    {σ τ : Simplices P} (f : σ ⟶ τ) (x : (subdivisionDiagramAt P d).obj σ) :
    ((chainsCocone P).ι.app τ).app d ((subdivisionDiagramAt P d).map f x) =
      ((chainsCocone P).ι.app σ).app d x :=
  ConcreteCategory.congr_hom (congr($((chainsCocone P).w f).app d)) x

-- Once the simplex maps are injective, two copies of the same flag meet in the simplex
-- given by its largest chain. This works even when the original carriers are incomparable.
private theorem chainRepresentatives_eq {P : PartOrd.{u}} {d : SimplexCategoryᵒᵖ}
    {A B : NonemptyFiniteChains P} (x : (subdivisionDiagramAt P d).obj (chainSimplex A))
    (y : (subdivisionDiagramAt P d).obj (chainSimplex B))
    (h : ((chainsCocone P).ι.app (chainSimplex A)).app d x =
      ((chainsCocone P).ι.app (chainSimplex B)).app d y) :
    (subdivisionDiagramAt P d).ιColimitType _ x = (subdivisionDiagramAt P d).ιColimitType _ y := by
  let M := largestChain (((chainsCocone P).ι.app (chainSimplex A)).app d x)
  have hA : M ≤ A := largestChain_le A x
  have hB : M ≤ B := by
    dsimp [M]
    rw [h]
    exact largestChain_le B y
  obtain ⟨z, hz⟩ := exists_chainLift (((chainsCocone P).ι.app (chainSimplex A)).app d x) M le_rfl
  have hx : (subdivisionDiagramAt P d).map (chainSimplexHomOfLE hA) z = x :=
    injective_chainLeg A d ((cocone_naturality_app (chainSimplexHomOfLE hA) z).trans hz)
  have hy : (subdivisionDiagramAt P d).map (chainSimplexHomOfLE hB) z = y :=
    injective_chainLeg B d ((cocone_naturality_app (chainSimplexHomOfLE hB) z).trans (hz.trans h))
  rw [← hx, ← hy, Functor.ιColimitType_map, Functor.ιColimitType_map]

-- Every representative first factors through the simplex enumerating the image of its
-- vertex map. In particular, repeated vertices in that map introduce no new identifications.
private def chainsIsColimit (P : PartOrd.{u}) : IsColimit (chainsCocone P) :=
  evaluationJointlyReflectsColimits _ fun d => by
    let c := ((evaluation _ _).obj d).mapCocone (chainsCocone P)
    let F := subdivisionDiagramAt P d
    apply ((Types.isColimit_iff_coconeTypesIsColimit c).mpr ?_).some
    constructor
    constructor
    · intro x y h
      obtain ⟨σ, x, rfl⟩ := F.ιColimitType_jointly_surjective x
      obtain ⟨τ, y, rfl⟩ := F.ιColimitType_jointly_surjective y
      change ((chainsCocone P).ι.app σ).app d x = ((chainsCocone P).ι.app τ).app d y at h
      rw [← F.ιColimitType_map (normalizeSimplex σ) x,
        ← F.ιColimitType_map (normalizeSimplex τ) y]
      apply chainRepresentatives_eq
      exact (cocone_naturality_app (normalizeSimplex σ) x).trans
        (h.trans (cocone_naturality_app (normalizeSimplex τ) y).symm)
    · apply (Functor.CoconeTypes.descColimitType_surjective_iff _).mpr
      intro y
      obtain ⟨x, hx⟩ := exists_chainLift y (largestChain y) le_rfl
      exact ⟨chainSimplex (largestChain y), x, hx⟩

private def sdNerveIsoApp (P : PartOrd.{u}) :
    SSet.sd.obj (Nerve.obj P) ≅ Nerve.obj (Chains.obj P) :=
  (actualSubdivisionIsColimit P).coconePointUniqueUpToIso (chainsIsColimit P)

@[reassoc] private theorem sdNerveIsoApp_fac {P : PartOrd.{u}} {n : SimplexCategory}
    (σ : SSet.stdSimplex.obj n ⟶ Nerve.obj P) :
    SSet.stdSimplex.sdIso.inv.app n ≫ SSet.sd.map σ ≫ (sdNerveIsoApp P).hom =
      Nerve.map (Chains.map (simplexOrderMap σ)) := by
  rw [← Category.assoc]
  exact IsColimit.comp_coconePointUniqueUpToIso_hom (actualSubdivisionIsColimit P)
      (chainsIsColimit P) (CostructuredArrow.mk σ)

/-- The actual subdivision of a poset nerve is naturally the nerve of its finite chains. -/
@[no_expose] def sdPosetNerveIso :
    PartOrd.nerveFunctor.{u} ⋙ SSet.sd ≅
      PartOrd.nonemptyFiniteChainsFunctor ⋙ PartOrd.nerveFunctor :=
  NatIso.ofComponents sdNerveIsoApp fun {P Q} f => by
    apply (actualSubdivisionIsColimit P).hom_ext
    intro σ
    change (SSet.stdSimplex.sdIso.inv.app σ.left ≫ SSet.sd.map σ.hom) ≫
        SSet.sd.map (Nerve.map f) ≫ (sdNerveIsoApp Q).hom =
      (SSet.stdSimplex.sdIso.inv.app σ.left ≫ SSet.sd.map σ.hom) ≫
        (sdNerveIsoApp P).hom ≫ Nerve.map (Chains.map f)
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, sdNerveIsoApp_fac, sdNerveIsoApp_fac_assoc,
      simplexOrderMap_post, Functor.map_comp, Functor.map_comp]
    rfl

/-- On a representable indexed by a monotone map, the comparison takes the direct image
of each member of the flag. -/
@[reassoc]
theorem sdPosetNerveIso_hom_simplex {P : PartOrd.{u}} {n : SimplexCategory}
    (f : SimplexCategory.toPartOrd.obj n ⟶ P) :
    SSet.stdSimplex.sdIso.inv.app n ≫
        SSet.sd.map ((SSet.stdSimplex.isoNerve n.len).hom ≫ PartOrd.nerveFunctor.map f) ≫
        sdPosetNerveIso.hom.app P =
      PartOrd.nerveFunctor.map (PartOrd.nonemptyFiniteChainsFunctor.map f) := by
  change SSet.stdSimplex.sdIso.inv.app n ≫ SSet.sd.map (nerveSimplex f) ≫
      (sdNerveIsoApp P).hom = _
  rw [sdNerveIsoApp_fac, simplexOrderMap_nerveSimplex]

end

end LeanFormalizations.Quasicategories
