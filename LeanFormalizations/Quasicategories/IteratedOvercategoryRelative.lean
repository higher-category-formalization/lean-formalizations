module

public import LeanFormalizations.Quasicategories.IteratedOvercategory
public import LeanFormalizations.Quasicategories.OvercategoryRelativeFiber
public import LeanFormalizations.Quasicategories.CartesianEdges

/-!
# Relative projections from iterated overcategories

Restricting a cone diagram and taking the projection from its vertex
overcategory agree under the join associator. For a point diagram, this
identifies the relative projection at the cone vertex with the actual
Cartesian edge comparison from HTT Definition 2.4.1.1.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

variable {K X : SSet.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The relative projection for a cone vertex in an overcategory is the
relative comparison that restricts the original cone diagram. -/
noncomputable def iteratedRelativeProjectionIso {Y : SSet.{u}}
    (p : K ⟶ X) (q : X ⟶ Y) (c : (leftJoinExtensions p) _⦋0⦌) :
    Arrow.mk (leftJoinExtensionsRelativeProjection
      (SSet.const c : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p) (leftJoinExtensionsPostcomp p q)) ≅
    Arrow.mk (leftJoinExtensionsRelativeComparison (simplicialJoinInr (Δ[0] : SSet.{u}) K)
      (overcategoryConeDiagram p c) q) := by
  let P := (Δ[0] : SSet.{u})
  let i := simplicialJoinInr P K
  let h := leftJoinExtensionsPostcomp p q
  let c' := h.app (op ⦋0⦌) c
  let v : P ⟶ leftJoinExtensions p := SSet.const c
  let v' : P ⟶ leftJoinExtensions (p ≫ q) := SSet.const c'
  let d := overcategoryConeDiagram p c
  let d' := overcategoryConeDiagram (p ≫ q) c'
  let hd : i ≫ d = p := simplicialJoinInr_overcategoryConeDiagram p c
  let hd' : i ≫ d' = p ≫ q := simplicialJoinInr_overcategoryConeDiagram (p ≫ q) c'
  let he : d ≫ q = d' := overcategoryConeDiagram_postcomp p q c
  let hv : v ≫ h = v' := SSet.const_comp c h
  let he' : i ≫ (d ≫ q) = p ≫ q :=
    (congrArg (i ≫ ·) he).trans hd'
  let α := leftJoinExtensionsPostcomp (i ≫ d) q ≫ (leftJoinExtensionsAssocIso i d q).hom
  let β := leftJoinExtensionsRestrict i (d ≫ q)
  let proj := leftJoinExtensionsProjection (v ≫ h)
  let eA := eqToIso (congrArg leftJoinExtensions hd.symm)
  let eB := eqToIso (congrArg leftJoinExtensions hv) ≪≫ iteratedOvercategoryIso (p ≫ q) c' ≪≫
    eqToIso (congrArg leftJoinExtensions he.symm)
  let eC := eqToIso (congrArg leftJoinExtensions he'.symm)
  have ha : h ≫ eC.hom = eA.hom ≫ α := by
    change _ ≫ eqToHom (congrArg leftJoinExtensions he'.symm) =
      eqToHom (congrArg leftJoinExtensions hd.symm) ≫
        leftJoinExtensionsPostcomp (i ≫ d) q ≫ (leftJoinExtensionsAssocIso i d q).hom
    symm
    calc
      _ = (eqToHom (congrArg leftJoinExtensions hd.symm) ≫
          leftJoinExtensionsPostcomp (i ≫ d) q) ≫ (leftJoinExtensionsAssocIso i d q).hom :=
        (Category.assoc _ _ _).symm
      _ = (h ≫ eqToHom (congrArg leftJoinExtensions (congrArg (· ≫ q) hd.symm))) ≫
          (leftJoinExtensionsAssocIso i d q).hom :=
        congrArg (· ≫ (leftJoinExtensionsAssocIso i d q).hom)
          (leftJoinExtensionsPostcomp_eqToHom hd.symm q)
      _ = _ := by
        simp only [Category.assoc, leftJoinExtensionsAssocIso_hom_eqToHom, eqToHom_trans]
  have hb : proj ≫ eC.hom = eB.hom ≫ β := by
    apply (cancel_mono eC.inv).1
    have norm := iteratedOvercategoryIso_hom_comp_restrict (p ≫ q) c'
    have hp := leftJoinExtensions_transport_projection hv
    change (proj ≫ eC.hom) ≫ eC.inv =
      ((eqToHom (congrArg leftJoinExtensions hv) ≫ (iteratedOvercategoryIso (p ≫ q) c').hom ≫
        eqToHom (congrArg leftJoinExtensions he.symm)) ≫
        leftJoinExtensionsRestrict i (d ≫ q)) ≫ eqToHom (congrArg leftJoinExtensions he')
    rw [Category.assoc proj, Iso.hom_inv_id, Category.comp_id]
    have hist : (eqToHom (congrArg leftJoinExtensions he.symm) ≫
          leftJoinExtensionsRestrict i (d ≫ q)) ≫ eqToHom (congrArg leftJoinExtensions he') =
        leftJoinExtensionsRestrict i d' ≫ eqToHom (congrArg leftJoinExtensions hd') := by
      rw [leftJoinExtensionsRestrict_eqToHom i he.symm, Category.assoc, eqToHom_trans]
    calc
      _ = eqToHom (congrArg leftJoinExtensions hv) ≫ leftJoinExtensionsProjection v' := hp.symm
      _ = eqToHom (congrArg leftJoinExtensions hv) ≫
          ((iteratedOvercategoryIso (p ≫ q) c').hom ≫
            leftJoinExtensionsRestrict i d' ≫ eqToHom (congrArg leftJoinExtensions hd')) :=
        (congrArg (eqToHom (congrArg leftJoinExtensions hv) ≫ ·) norm).symm
      _ = _ := by
        simpa only [Category.assoc] using
          (congrArg (fun m ↦ eqToHom (congrArg leftJoinExtensions hv) ≫ (iteratedOvercategoryIso (p ≫ q) c').hom ≫ m) hist).symm
  let pb : IsPullback (pullback.fst h proj ≫ eA.hom) (pullback.snd h proj ≫ eB.hom) α β :=
    (IsPullback.of_hasPullback h proj).of_iso (Iso.refl _) eA eB eC (by simp) (by simp) ha hb
  refine Arrow.isoMk (iteratedOvercategoryIso p c) pb.isoPullback ?_
  change (iteratedOvercategoryIso p c).hom ≫ leftJoinExtensionsRelativeComparison i d q =
    leftJoinExtensionsRelativeProjection v h ≫ pb.isoPullback.hom
  apply pullback.hom_ext
  · rw [Category.assoc, leftJoinExtensionsRelativeComparison_fst,
      Category.assoc, pb.isoPullback_hom_fst, ← Category.assoc,
      leftJoinExtensionsRelativeProjection_fst]
    apply (cancel_mono eA.inv).1
    rw [Category.assoc (leftJoinExtensionsProjection v), Iso.hom_inv_id, Category.comp_id]
    exact iteratedOvercategoryIso_hom_comp_restrict p c
  · rw [Category.assoc, leftJoinExtensionsRelativeComparison_snd,
      Category.assoc, pb.isoPullback_hom_snd, ← Category.assoc,
      leftJoinExtensionsRelativeProjection_snd]
    let e := eqToIso (congrArg leftJoinExtensions he)
    apply (cancel_mono e.hom).1
    change ((iteratedOvercategoryIso p c).hom ≫ leftJoinExtensionsPostcomp d q) ≫ e.hom =
      (leftJoinExtensionsPostcomp v h ≫
        eqToHom (congrArg leftJoinExtensions hv) ≫ (iteratedOvercategoryIso (p ≫ q) c').hom ≫ e.inv) ≫ e.hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact (iteratedOvercategoryIso_hom_postcomp p q c).symm


/-- For a point diagram, the actual slice-vertex relative projection
detects cartesianness of the edge represented by its cone. -/
theorem isCartesianEdge_iff_rlp_iteratedRelativeProjection {Y : SSet.{u}}
    (p : (Δ[0] : SSet.{u}) ⟶ X) (q : X ⟶ Y) (c : (leftJoinExtensions p) _⦋0⦌) :
    IsCartesianEdge q ((simplicialJoinStdIso 0 0).inv ≫ overcategoryConeDiagram p c) ↔
      (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRelativeProjection
        (SSet.const c : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p) (leftJoinExtensionsPostcomp p q)) := by
  let P := (Δ[0] : SSet.{u})
  let i := simplicialJoinInr P P
  let j := SSet.stdSimplex.δ.{u} (0 : Fin 2)
  let d := overcategoryConeDiagram p c
  let iso := simplicialJoinStdIso.{u} 0 0
  let e := iso.inv ≫ d
  have arm : i ≫ iso.hom = j := by
    change simplicialJoinInr P P ≫ (simplicialJoinStdIso 0 0).hom = SSet.stdSimplex.δ 0
    rw [simplicialJoinStdIso_inr]
    congr 1
    ext k
    fin_cases k
    rfl
  let r := leftJoinExtensionsRelativeComparisonIsoOfReindex (𝟙 P) iso.hom i j
    (by rw [Category.id_comp, arm]) d e (iso.hom_inv_id_assoc d) q
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (r ≪≫ (iteratedRelativeProjectionIso p q c).symm))

end LeanFormalizations.Quasicategories
