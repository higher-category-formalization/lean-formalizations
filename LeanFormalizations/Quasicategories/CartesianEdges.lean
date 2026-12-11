module

public import LeanFormalizations.Quasicategories.OvercategoryRelativeComparison
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
public import LeanFormalizations.Quasicategories.RelativeSliceOpposite
public import LeanFormalizations.Quasicategories.CocartesianFibrations
public import Mathlib.AlgebraicTopology.SimplexCategory.Rev

/-!
# Cartesian edges and reversal of standard endpoints

Isomorphisms of fixed diagram shapes transport the actual relative
overcategory comparisons. Reversing the standard edge exchanges its
initial and terminal cofaces, identifying the cocartesian comparison with
the cartesian comparison of the represented opposite edge.

[HTT Definition 2.4.1.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L23-L29)
[HTT definition of cocartesian edges by opposite](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L133-L136)
-/

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial
open SSet

public section

universe u

namespace LeanFormalizations.Quasicategories

private noncomputable def reindexedOvercategoryIso {K L X : SSet.{u}}
    (f : K ⟶ L) [IsIso f] (p : L ⟶ X) {p' : K ⟶ X} (h : f ≫ p = p') :
    leftJoinExtensions p ≅ leftJoinExtensions p' :=
  let : IsIso (leftJoinExtensionsRestrict f p) := isIso_leftJoinExtensionsRestrict f p
  asIso (leftJoinExtensionsRestrict f p) ≪≫ eqToIso (congrArg leftJoinExtensions h)

private theorem reindexedOvercategoryIso_postcomp {K L X Y : SSet.{u}}
    (f : K ⟶ L) [IsIso f] (p : L ⟶ X) {p' : K ⟶ X} (h : f ≫ p = p') (q : X ⟶ Y) :
    leftJoinExtensionsPostcomp p q ≫
        (reindexedOvercategoryIso f (p ≫ q) ((Category.assoc f p q).symm.trans
          (congrArg (· ≫ q) h))).hom =
      (reindexedOvercategoryIso f p h).hom ≫ leftJoinExtensionsPostcomp p' q := by
  simp only [reindexedOvercategoryIso, Iso.trans_hom, asIso_hom, eqToIso.hom, ← Category.assoc]
  rw [← leftJoinExtensionsRestrict_postcomp, leftJoinExtensionsAssocIso_hom_eqToHom]
  simp only [Category.assoc, eqToHom_trans]
  exact congrArg (leftJoinExtensionsRestrict f p ≫ ·)
    (leftJoinExtensionsPostcomp_eqToHom h q).symm

private theorem leftJoinExtensionsRestrict_reassoc {K L M X : SSet.{u}}
    (k : K ⟶ L) (l : L ⟶ M) (p : M ⟶ X) :
    leftJoinExtensionsRestrict l p ≫ leftJoinExtensionsRestrict k (l ≫ p) =
      leftJoinExtensionsRestrict (k ≫ l) p ≫
        eqToHom (congrArg leftJoinExtensions (Category.assoc k l p)) := by
  rw [leftJoinExtensionsRestrict_comp]
  simp

private theorem leftJoinExtensions_shape_restrict_congr {K L X : SSet.{u}}
    {k k' : K ⟶ L} (h : k = k') (p : L ⟶ X) :
    leftJoinExtensionsRestrict k p ≫
      eqToHom (congrArg leftJoinExtensions (congrArg (· ≫ p) h)) =
        leftJoinExtensionsRestrict k' p := by
  subst k'
  simp

private theorem leftJoinExtensionsRestrict_reassoc_transport {K L M X : SSet.{u}}
    (k : K ⟶ L) (l : L ⟶ M) (p : M ⟶ X) {p' : K ⟶ X}
    (h : k ≫ l ≫ p = p') :
    leftJoinExtensionsRestrict l p ≫ leftJoinExtensionsRestrict k (l ≫ p) ≫
        eqToHom (congrArg leftJoinExtensions h) =
      leftJoinExtensionsRestrict (k ≫ l) p ≫
        eqToHom (congrArg leftJoinExtensions ((Category.assoc k l p).trans h)) := by
  rw [← Category.assoc, leftJoinExtensionsRestrict_reassoc k l p]
  simp only [Category.assoc, eqToHom_trans]

private theorem reindexedOvercategoryIso_restrict {K K' L L' X : SSet.{u}}
    (a : K ⟶ K') (b : L ⟶ L') [IsIso a] [IsIso b]
    (k : K ⟶ L) (k' : K' ⟶ L') (h : a ≫ k' = k ≫ b)
    (p : L ⟶ X) (p' : L' ⟶ X)
    (hD : b ≫ p' = p) (hA : a ≫ k' ≫ p' = k ≫ p) :
    leftJoinExtensionsRestrict k' p' ≫ (reindexedOvercategoryIso a (k' ≫ p') hA).hom =
      (reindexedOvercategoryIso b p' hD).hom ≫ leftJoinExtensionsRestrict k p := by
  simp only [reindexedOvercategoryIso, Iso.trans_hom, asIso_hom, eqToIso.hom]
  rw [Category.assoc, leftJoinExtensionsRestrict_eqToHom k hD]
  rw [leftJoinExtensionsRestrict_reassoc_transport a k' p' hA,
    leftJoinExtensionsRestrict_reassoc_transport k b p' (congrArg (k ≫ ·) hD)]
  exact (congrArg (· ≫ eqToHom (congrArg leftJoinExtensions
    ((Category.assoc k b p').trans (congrArg (k ≫ ·) hD))))
      (leftJoinExtensions_shape_restrict_congr h p')).symm.trans (by
        simp only [Category.assoc, eqToHom_trans]) |>.symm

private theorem reindexedOvercategoryIso_assoc {K K' L L' X Y : SSet.{u}}
    (a : K ⟶ K') [IsIso a] (k : K ⟶ L) (k' : K' ⟶ L')
    (p : L ⟶ X) (p' : L' ⟶ X) (q : X ⟶ Y)
    (hA : a ≫ (k' ≫ p') ≫ q = (k ≫ p) ≫ q)
    (hC : a ≫ k' ≫ p' ≫ q = k ≫ p ≫ q) :
    (leftJoinExtensionsAssocIso k' p' q).hom ≫
        (reindexedOvercategoryIso a (k' ≫ p' ≫ q) hC).hom =
      (reindexedOvercategoryIso a ((k' ≫ p') ≫ q) hA).hom ≫
        (leftJoinExtensionsAssocIso k p q).hom := by
  simp only [reindexedOvercategoryIso, Iso.trans_hom, asIso_hom, eqToIso.hom,
    leftJoinExtensionsAssocIso_hom_eqToHom]
  simp only [Category.assoc]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ eqToHom (congrArg leftJoinExtensions hC))
      (leftJoinExtensionsRestrict_eqToHom a (Category.assoc k' p' q))).trans (by
        simp only [Category.assoc, eqToHom_trans]))

/-- The relative overcategory comparison is invariant under isomorphic diagram shapes. -/
noncomputable def leftJoinExtensionsRelativeComparisonIsoOfReindex
    {K K' L L' X Y : SSet.{u}} (a : K ⟶ K') (b : L ⟶ L') [IsIso a] [IsIso b]
    (k : K ⟶ L) (k' : K' ⟶ L') (h : a ≫ k' = k ≫ b)
    (p : L ⟶ X) (p' : L' ⟶ X) (hD : b ≫ p' = p) (q : X ⟶ Y) :
    Arrow.mk (leftJoinExtensionsRelativeComparison k' p' q) ≅
      Arrow.mk (leftJoinExtensionsRelativeComparison k p q) := by
  let hA : a ≫ k' ≫ p' = k ≫ p := (Category.assoc a k' p').symm.trans
    ((congrArg (· ≫ p') h).trans ((Category.assoc k b p').trans (congrArg (k ≫ ·) hD)))
  let hB : b ≫ p' ≫ q = p ≫ q :=
    (Category.assoc b p' q).symm.trans (congrArg (· ≫ q) hD)
  let hC : a ≫ k' ≫ p' ≫ q = k ≫ p ≫ q := (Category.assoc a k' (p' ≫ q)).symm.trans
    ((congrArg (· ≫ p' ≫ q) h).trans ((Category.assoc k b (p' ≫ q)).trans (congrArg (k ≫ ·) hB)))
  let eD := reindexedOvercategoryIso b p' hD
  let eA := reindexedOvercategoryIso a (k' ≫ p') hA
  let eB := reindexedOvercategoryIso b (p' ≫ q) hB
  let eC := reindexedOvercategoryIso a (k' ≫ p' ≫ q) hC
  let f := leftJoinExtensionsPostcomp (k ≫ p) q ≫ (leftJoinExtensionsAssocIso k p q).hom
  let g := leftJoinExtensionsRestrict k (p ≫ q)
  let f' := leftJoinExtensionsPostcomp (k' ≫ p') q ≫ (leftJoinExtensionsAssocIso k' p' q).hom
  let g' := leftJoinExtensionsRestrict k' (p' ≫ q)
  have hF : f' ≫ eC.hom = eA.hom ≫ f := by
    change (leftJoinExtensionsPostcomp (k' ≫ p') q ≫ _) ≫ eC.hom = _
    rw [Category.assoc, reindexedOvercategoryIso_assoc a k k' p p' q
      ((Category.assoc a (k' ≫ p') q).symm.trans (congrArg (· ≫ q) hA)) hC]
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (reindexedOvercategoryIso_postcomp a (k' ≫ p') hA q)).trans
        (Category.assoc _ _ _))
  have hG : g' ≫ eC.hom = eB.hom ≫ g :=
    reindexedOvercategoryIso_restrict a b k k' h (p ≫ q) (p' ≫ q) hB hC
  let P : IsPullback (pullback.fst f' g' ≫ eA.hom) (pullback.snd f' g' ≫ eB.hom) f g :=
    (IsPullback.of_hasPullback f' g').of_iso (Iso.refl _) eA eB eC
      (by simp only [Iso.refl_hom, Category.id_comp])
      (by simp only [Iso.refl_hom, Category.id_comp]) hF hG
  refine Arrow.isoMk eD P.isoPullback ?_
  change eD.hom ≫ leftJoinExtensionsRelativeComparison k p q =
    leftJoinExtensionsRelativeComparison k' p' q ≫ P.isoPullback.hom
  apply pullback.hom_ext
  · change (eD.hom ≫ leftJoinExtensionsRelativeComparison k p q) ≫ pullback.fst f g =
      (leftJoinExtensionsRelativeComparison k' p' q ≫ P.isoPullback.hom) ≫ pullback.fst f g
    calc
      _ = eD.hom ≫ leftJoinExtensionsRestrict k p :=
        (Category.assoc _ _ _).trans (congrArg (eD.hom ≫ ·)
          (leftJoinExtensionsRelativeComparison_fst _ _ _))
      _ = leftJoinExtensionsRestrict k' p' ≫ eA.hom :=
        (reindexedOvercategoryIso_restrict a b k k' h p p' hD hA).symm
      _ = (leftJoinExtensionsRelativeComparison k' p' q ≫ pullback.fst f' g') ≫ eA.hom :=
        congrArg (· ≫ eA.hom) (leftJoinExtensionsRelativeComparison_fst _ _ _).symm
      _ = _ := (Category.assoc _ _ _).trans
        ((congrArg (leftJoinExtensionsRelativeComparison k' p' q ≫ ·) P.isoPullback_hom_fst).symm.trans
          (Category.assoc _ _ _).symm)
  · change (eD.hom ≫ leftJoinExtensionsRelativeComparison k p q) ≫ pullback.snd f g =
      (leftJoinExtensionsRelativeComparison k' p' q ≫ P.isoPullback.hom) ≫ pullback.snd f g
    calc
      _ = eD.hom ≫ leftJoinExtensionsPostcomp p q :=
        (Category.assoc _ _ _).trans (congrArg (eD.hom ≫ ·)
          (leftJoinExtensionsRelativeComparison_snd _ _ _))
      _ = leftJoinExtensionsPostcomp p' q ≫ eB.hom :=
        (reindexedOvercategoryIso_postcomp b p' hD q).symm
      _ = (leftJoinExtensionsRelativeComparison k' p' q ≫ pullback.snd f' g') ≫ eB.hom :=
        congrArg (· ≫ eB.hom) (leftJoinExtensionsRelativeComparison_snd _ _ _).symm
      _ = _ := (Category.assoc _ _ _).trans
        ((congrArg (leftJoinExtensionsRelativeComparison k' p' q ≫ ·) P.isoPullback_hom_snd).symm.trans
          (Category.assoc _ _ _).symm)
/-- The reindexing comparison preserves the restriction projection of the relative target. -/
theorem leftJoinExtensionsRelativeComparisonIsoOfReindex_hom_right_fst
    {K K' L L' X Y : SSet.{u}} (a : K ⟶ K') (b : L ⟶ L') [IsIso a] [IsIso b]
    (k : K ⟶ L) (k' : K' ⟶ L') (h : a ≫ k' = k ≫ b)
    (p : L ⟶ X) (p' : L' ⟶ X) (hD : b ≫ p' = p) (q : X ⟶ Y) :
    (leftJoinExtensionsRelativeComparisonIsoOfReindex a b k k' h p p' hD q).hom.right ≫
        pullback.fst _ _ =
      pullback.fst
        (leftJoinExtensionsPostcomp (k' ≫ p') q ≫ (leftJoinExtensionsAssocIso k' p' q).hom)
        (leftJoinExtensionsRestrict k' (p' ≫ q)) ≫
      leftJoinExtensionsRestrict a (k' ≫ p') ≫
        eqToHom (congrArg leftJoinExtensions ((Category.assoc a k' p').symm.trans
          ((congrArg (· ≫ p') h).trans
            ((Category.assoc k b p').trans (congrArg (k ≫ ·) hD))))) := by
  unfold leftJoinExtensionsRelativeComparisonIsoOfReindex
  simp only [Arrow.isoMk_hom_right, IsPullback.isoPullback_hom_fst,
    reindexedOvercategoryIso, Iso.trans_hom, asIso_hom, eqToIso.hom]

/-- The reindexing comparison preserves the postcomposition projection of the relative target. -/
theorem leftJoinExtensionsRelativeComparisonIsoOfReindex_hom_right_snd
    {K K' L L' X Y : SSet.{u}} (a : K ⟶ K') (b : L ⟶ L') [IsIso a] [IsIso b]
    (k : K ⟶ L) (k' : K' ⟶ L') (h : a ≫ k' = k ≫ b)
    (p : L ⟶ X) (p' : L' ⟶ X) (hD : b ≫ p' = p) (q : X ⟶ Y) :
    (leftJoinExtensionsRelativeComparisonIsoOfReindex a b k k' h p p' hD q).hom.right ≫
        pullback.snd _ _ =
      pullback.snd
        (leftJoinExtensionsPostcomp (k' ≫ p') q ≫ (leftJoinExtensionsAssocIso k' p' q).hom)
        (leftJoinExtensionsRestrict k' (p' ≫ q)) ≫
      leftJoinExtensionsRestrict b (p' ≫ q) ≫
        eqToHom (congrArg leftJoinExtensions ((Category.assoc b p' q).symm.trans
          (congrArg (· ≫ q) hD))) := by
  unfold leftJoinExtensionsRelativeComparisonIsoOfReindex
  simp only [Arrow.isoMk_hom_right, IsPullback.isoPullback_hom_snd,
    reindexedOvercategoryIso, Iso.trans_hom, asIso_hom, eqToIso.hom]

local notation "O" => SSet.opFunctor

/-- Reversal carries the initial endpoint inclusion to the terminal endpoint inclusion. -/
theorem op_initialEndpoint_hom_eq_terminalEndpoint :
    SSet.opFunctor.{u}.map (stdSimplex.δ (1 : Fin 2)) ≫ (stdSimplex.opIso ⦋1⦌).hom =
      (stdSimplex.opIso ⦋0⦌).hom ≫ stdSimplex.δ (0 : Fin 2) := by
  let e₀ := stdSimplex.opIso.{u} ⦋0⦌
  let e₁ := stdSimplex.opIso.{u} ⦋1⦌
  have h := stdSimplex_opIso_inv_naturality.{u} (SimplexCategory.δ (0 : Fin 2))
  rw [SimplexCategory.rev_map_δ, show (0 : Fin 2).rev = 1 by decide] at h
  change stdSimplex.δ (0 : Fin 2) ≫ e₁.inv =
    e₀.inv ≫ SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) at h
  change SSet.opFunctor.map (stdSimplex.δ (1 : Fin 2)) ≫ e₁.hom =
    e₀.hom ≫ stdSimplex.δ (0 : Fin 2)
  apply (cancel_epi e₀.inv).1
  rw [← Category.assoc, ← h, Category.assoc, e₁.inv_hom_id, Category.comp_id, e₀.inv_hom_id_assoc]


/-- The represented edge in the opposite simplicial set. -/
@[expose]
def opEdgeMap {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    (Δ[1] : SSet.{u}) ⟶ X.op :=
  (stdSimplex.opIso ⦋1⦌).inv ≫ (O).map e

/-- An edge is cartesian if the relative overcategory comparison at its
terminal endpoint lifts against every monomorphism. -/
@[expose]
def IsCartesianEdge {X Y : SSet.{u}} (p : X ⟶ Y)
    (e : (Δ[1] : SSet.{u}) ⟶ X) : Prop :=
  (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRelativeComparison
    (stdSimplex.δ (0 : Fin 2)) e p)

/-- Opposite exchanges the actual cocartesian and cartesian edge conditions. -/
theorem isCocartesianEdge_iff_isCartesianEdge_op {X Y : SSet.{u}}
    (p : X ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    IsCocartesianEdge p e ↔ IsCartesianEdge ((O).map p) (opEdgeMap e) := by
  let k := stdSimplex.δ.{u} (1 : Fin 2)
  let k' := stdSimplex.δ.{u} (0 : Fin 2)
  let a := stdSimplex.opIso.{u} ⦋0⦌
  let b := stdSimplex.opIso.{u} ⦋1⦌
  let e' := leftJoinExtensionsRelativeComparisonIsoOfReindex
    a.hom b.hom ((O).map k) k' op_initialEndpoint_hom_eq_terminalEndpoint.symm
    ((O).map e) (opEdgeMap e) (b.hom_inv_id_assoc _) ((O).map p)
  exact (rlp_monomorphisms_relativeComparison_op_iff k e p).trans
    (((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff e').symm)

end LeanFormalizations.Quasicategories
