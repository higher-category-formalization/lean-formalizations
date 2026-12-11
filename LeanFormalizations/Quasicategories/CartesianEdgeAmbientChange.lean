module

public import LeanFormalizations.Quasicategories.CartesianEdges

/-!
# Ambient isomorphisms and cartesian edges

An isomorphism of the ambient maps transports the actual relative
overcategory comparisons and both pullback projections. Applying this
transport to the simplicial opposite involution identifies cartesianness
with cocartesianness of the represented opposite edge.

[HTT Definition 2.4.1.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L23-L29)
[HTT opposite convention](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L133-L136)
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private noncomputable def ambientOvercategoryIso {K X X' : SSet.{u}}
    (e : X ≅ X') (p : K ⟶ X) (p' : K ⟶ X') (h : p ≫ e.hom = p') :
    leftJoinExtensions p ≅ leftJoinExtensions p' := by
  let i : Under.mk p ≅ Under.mk p' := Under.isoMk e h
  exact (leftJoinExtensionsArrow K ⋙ Arrow.leftFunc).mapIso i

private theorem ambientOvercategoryIso_hom {K X X' : SSet.{u}}
    (e : X ≅ X') (p : K ⟶ X) (p' : K ⟶ X') (h : p ≫ e.hom = p') :
    (ambientOvercategoryIso e p p' h).hom =
      leftJoinExtensionsPostcomp p e.hom ≫ eqToHom (congrArg leftJoinExtensions h) := by
  subst p'
  rw [eqToHom_refl, Category.comp_id]
  rfl

private theorem ambientOvercategoryIso_restrict {K L X X' : SSet.{u}}
    (e : X ≅ X') (k : K ⟶ L) (p : L ⟶ X) (p' : L ⟶ X')
    (hp : p ≫ e.hom = p') (hk : (k ≫ p) ≫ e.hom = k ≫ p') :
    leftJoinExtensionsRestrict k p ≫ (ambientOvercategoryIso e (k ≫ p) (k ≫ p') hk).hom =
      (ambientOvercategoryIso e p p' hp).hom ≫ leftJoinExtensionsRestrict k p' := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  apply Under.UnderMorphism.ext
  let r : simplicialJoin (stdSimplex.obj d.unop) L ⟶ X := t.right
  change ((simplicialJoinBifunctor.map (𝟙 _ ×ₘ k) ≫ r) ≫ e.hom) =
    simplicialJoinBifunctor.map (𝟙 _ ×ₘ k) ≫ (r ≫ e.hom)
  exact Category.assoc _ _ _

private theorem ambientOvercategoryIso_postcomp {K X X' Y Y' : SSet.{u}}
    (e : X ≅ X') (f : Y ≅ Y') (p : K ⟶ X) (p' : K ⟶ X') (q : X ⟶ Y) (q' : X' ⟶ Y')
    (hq : q ≫ f.hom = e.hom ≫ q') (hp : p ≫ e.hom = p')
    (hB : (p ≫ q) ≫ f.hom = p' ≫ q') :
    leftJoinExtensionsPostcomp p q ≫ (ambientOvercategoryIso f (p ≫ q) (p' ≫ q') hB).hom =
      (ambientOvercategoryIso e p p' hp).hom ≫ leftJoinExtensionsPostcomp p' q' := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  apply Under.UnderMorphism.ext
  change (t.right ≫ q) ≫ f.hom = (t.right ≫ e.hom) ≫ q'
  rw [Category.assoc, Category.assoc, hq]

private theorem ambientOvercategoryIso_assoc {K L X X' Y Y' : SSet.{u}}
    (f : Y ≅ Y') (k : K ⟶ L) (p : L ⟶ X) (p' : L ⟶ X') (q : X ⟶ Y) (q' : X' ⟶ Y')
    (hA : ((k ≫ p) ≫ q) ≫ f.hom = (k ≫ p') ≫ q')
    (hC : (k ≫ p ≫ q) ≫ f.hom = k ≫ p' ≫ q') :
    (leftJoinExtensionsAssocIso k p q).hom ≫
      (ambientOvercategoryIso f (k ≫ p ≫ q) (k ≫ p' ≫ q') hC).hom =
    (ambientOvercategoryIso f ((k ≫ p) ≫ q) ((k ≫ p') ≫ q') hA).hom ≫
      (leftJoinExtensionsAssocIso k p' q').hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  apply Under.UnderMorphism.ext
  let r : simplicialJoin (stdSimplex.obj d.unop) K ⟶ Y := t.right
  change (r ≫ 𝟙 Y) ≫ f.hom = (r ≫ f.hom) ≫ 𝟙 Y'
  simp only [Category.comp_id]

/-- Isomorphisms of both ambient simplicial sets transport the actual relative
overcategory comparison and its pullback projections. -/
noncomputable def leftJoinExtensionsRelativeComparisonIsoOfAmbient
    {K L X X' Y Y' : SSet.{u}} (k : K ⟶ L)
    (e : X ≅ X') (f : Y ≅ Y') (p : L ⟶ X) (p' : L ⟶ X') (q : X ⟶ Y) (q' : X' ⟶ Y')
    (hp : p ≫ e.hom = p') (hq : q ≫ f.hom = e.hom ≫ q') :
    Arrow.mk (leftJoinExtensionsRelativeComparison k p q) ≅
      Arrow.mk (leftJoinExtensionsRelativeComparison k p' q') := by
  have hA : (k ≫ p) ≫ e.hom = k ≫ p' := by rw [Category.assoc, hp]
  have hB : (p ≫ q) ≫ f.hom = p' ≫ q' := by rw [Category.assoc, hq, ← Category.assoc, hp]
  have hAC : ((k ≫ p) ≫ q) ≫ f.hom = (k ≫ p') ≫ q' := by
    rw [Category.assoc, hq, ← Category.assoc, hA]
  have hC : (k ≫ p ≫ q) ≫ f.hom = k ≫ p' ≫ q' := by rw [Category.assoc, hB]
  let aD := ambientOvercategoryIso e p p' hp
  let aA := ambientOvercategoryIso e (k ≫ p) (k ≫ p') hA
  let aB := ambientOvercategoryIso f (p ≫ q) (p' ≫ q') hB
  let aC := ambientOvercategoryIso f (k ≫ p ≫ q) (k ≫ p' ≫ q') hC
  let v := leftJoinExtensionsPostcomp (k ≫ p) q ≫ (leftJoinExtensionsAssocIso k p q).hom
  let w := leftJoinExtensionsRestrict k (p ≫ q)
  let v' := leftJoinExtensionsPostcomp (k ≫ p') q' ≫ (leftJoinExtensionsAssocIso k p' q').hom
  let w' := leftJoinExtensionsRestrict k (p' ≫ q')
  have hV : v ≫ aC.hom = aA.hom ≫ v' := by
    change (leftJoinExtensionsPostcomp (k ≫ p) q ≫ _) ≫ aC.hom = _
    rw [Category.assoc, ambientOvercategoryIso_assoc f k p p' q q' hAC hC]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (ambientOvercategoryIso_postcomp e f (k ≫ p) (k ≫ p') q q' hq hA hAC)).trans
        (Category.assoc _ _ _))
  have hW : w ≫ aC.hom = aB.hom ≫ w' := ambientOvercategoryIso_restrict f k _ _ hB hC
  let P : IsPullback (pullback.fst v w ≫ aA.hom) (pullback.snd v w ≫ aB.hom) v' w' :=
    (IsPullback.of_hasPullback v w).of_iso (Iso.refl _) aA aB aC
      (by simp only [Iso.refl_hom, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.id_comp]) hV hW
  refine Arrow.isoMk aD P.isoPullback ?_
  apply pullback.hom_ext
  · change (aD.hom ≫ leftJoinExtensionsRelativeComparison k p' q') ≫ pullback.fst v' w' =
      (leftJoinExtensionsRelativeComparison k p q ≫ P.isoPullback.hom) ≫ pullback.fst v' w'
    rw [Category.assoc, leftJoinExtensionsRelativeComparison_fst, Category.assoc,
      P.isoPullback_hom_fst, ← Category.assoc, leftJoinExtensionsRelativeComparison_fst]
    exact (ambientOvercategoryIso_restrict e k p p' hp hA).symm
  · change (aD.hom ≫ leftJoinExtensionsRelativeComparison k p' q') ≫ pullback.snd v' w' =
      (leftJoinExtensionsRelativeComparison k p q ≫ P.isoPullback.hom) ≫ pullback.snd v' w'
    rw [Category.assoc, leftJoinExtensionsRelativeComparison_snd, Category.assoc,
      P.isoPullback_hom_snd, ← Category.assoc, leftJoinExtensionsRelativeComparison_snd]
    exact (ambientOvercategoryIso_postcomp e f p p' q q' hq hp hB).symm

/-- The relative ambient change preserves the restriction projection. -/
theorem leftJoinExtensionsRelativeComparisonIsoOfAmbient_hom_right_fst
    {K L X X' Y Y' : SSet.{u}} (k : K ⟶ L)
    (e : X ≅ X') (f : Y ≅ Y') (p : L ⟶ X) (p' : L ⟶ X') (q : X ⟶ Y) (q' : X' ⟶ Y')
    (hp : p ≫ e.hom = p') (hq : q ≫ f.hom = e.hom ≫ q') :
    (leftJoinExtensionsRelativeComparisonIsoOfAmbient k e f p p' q q' hp hq).hom.right ≫
        pullback.fst _ _ =
      pullback.fst (leftJoinExtensionsPostcomp (k ≫ p) q ≫ (leftJoinExtensionsAssocIso k p q).hom)
        (leftJoinExtensionsRestrict k (p ≫ q)) ≫ leftJoinExtensionsPostcomp (k ≫ p) e.hom ≫
          eqToHom (congrArg leftJoinExtensions ((Category.assoc k p e.hom).trans (congrArg (k ≫ ·) hp))) := by
  unfold leftJoinExtensionsRelativeComparisonIsoOfAmbient
  simp only [Arrow.isoMk_hom_right, IsPullback.isoPullback_hom_fst, ambientOvercategoryIso_hom]

/-- The relative ambient change preserves the postcomposition projection. -/
theorem leftJoinExtensionsRelativeComparisonIsoOfAmbient_hom_right_snd
    {K L X X' Y Y' : SSet.{u}} (k : K ⟶ L)
    (e : X ≅ X') (f : Y ≅ Y') (p : L ⟶ X) (p' : L ⟶ X') (q : X ⟶ Y) (q' : X' ⟶ Y')
    (hp : p ≫ e.hom = p') (hq : q ≫ f.hom = e.hom ≫ q') :
    (leftJoinExtensionsRelativeComparisonIsoOfAmbient k e f p p' q q' hp hq).hom.right ≫
        pullback.snd _ _ =
      pullback.snd (leftJoinExtensionsPostcomp (k ≫ p) q ≫ (leftJoinExtensionsAssocIso k p q).hom)
        (leftJoinExtensionsRestrict k (p ≫ q)) ≫ leftJoinExtensionsPostcomp (p ≫ q) f.hom ≫
          eqToHom (congrArg leftJoinExtensions ((Category.assoc p q f.hom).trans
            ((congrArg (p ≫ ·) hq).trans
              ((Category.assoc p e.hom q').symm.trans (congrArg (· ≫ q') hp))))) := by
  unfold leftJoinExtensionsRelativeComparisonIsoOfAmbient
  simp only [Arrow.isoMk_hom_right, IsPullback.isoPullback_hom_snd, ambientOvercategoryIso_hom]

private theorem stdSimplex_opIso_one_involutive :
    ((stdSimplex.opIso.{u} ⦋1⦌).inv ≫ SSet.opFunctor.map (stdSimplex.opIso ⦋1⦌).inv) ≫
        SSet.opFunctorCompOpFunctorIso.hom.app Δ[1] = 𝟙 Δ[1] := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

/-- Reversing a represented edge twice identifies it with the original edge. -/
theorem opEdgeMap_opEdgeMap_hom {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    opEdgeMap (opEdgeMap e) ≫ SSet.opFunctorCompOpFunctorIso.hom.app X = e := by
  let O := SSet.opFunctor.{u}
  have h := SSet.opFunctorCompOpFunctorIso.hom.naturality e
  change O.map (O.map e) ≫ SSet.opFunctorCompOpFunctorIso.hom.app X =
    SSet.opFunctorCompOpFunctorIso.hom.app Δ[1] ≫ e at h
  dsimp only [opEdgeMap]
  rw [Functor.map_comp, Category.assoc, Category.assoc, h, ← Category.assoc,
    ← Category.assoc, stdSimplex_opIso_one_involutive, Category.id_comp]

/-- The cartesian edge condition is cocartesian on the represented opposite edge. -/
theorem isCartesianEdge_iff_isCocartesianEdge_op {X Y : SSet.{u}}
    (p : X ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCartesianEdge p e ↔ IsCocartesianEdge (SSet.opFunctor.map p) (opEdgeMap e) := by
  let i := leftJoinExtensionsRelativeComparisonIsoOfAmbient (stdSimplex.δ (0 : Fin 2))
    (SSet.opFunctorCompOpFunctorIso.app X) (SSet.opFunctorCompOpFunctorIso.app Y)
    (opEdgeMap (opEdgeMap e)) e (SSet.opFunctor.map (SSet.opFunctor.map p)) p
    (opEdgeMap_opEdgeMap_hom e) (SSet.opFunctorCompOpFunctorIso.hom.naturality p)
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff i).symm.trans
    (isCocartesianEdge_iff_isCartesianEdge_op (SSet.opFunctor.map p) (opEdgeMap e)).symm

end LeanFormalizations.Quasicategories
