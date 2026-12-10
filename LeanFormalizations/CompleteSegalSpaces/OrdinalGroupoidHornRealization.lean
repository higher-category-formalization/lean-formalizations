module

public import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidFaceRealization
public import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Realization of horns in the ordinal-groupoid weights

The ordinary horn and the ordinal-groupoid horn are colimits of the same
pattern of cofaces and their pairwise intersections. The face comparisons
identify the two diagrams after vertical realization. This identifies the
realized ordinary horn inclusion with a categorical anodyne inclusion.
Adjunction then gives Kan lifting for the vertical singular functor on
categorical fibrations, using the weights of Riehl–Verity E.2.2(ii).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.CompleteSegalSpaces

private abbrev HornIndex {n : ℕ} (i : Fin (n + 2)) := { j : Fin (n + 2) // j ≠ i }

private def faceVertices {n : ℕ} (j : Fin (n + 2)) : Finset (Fin (n + 2)) := {j}ᶜ

private theorem standardHornCover {n : ℕ} (i : Fin (n + 2)) :
    Subcomplex.MulticoequalizerDiagram (horn.{u} (n + 1) i)
      (fun j : HornIndex i ↦ stdSimplex.face (faceVertices j.1))
      (fun j k : HornIndex i ↦ stdSimplex.face (faceVertices j.1 ∩ faceVertices k.1)) where
  iSup_eq := (horn_eq_iSup _ _).symm
  eq_inf _ _ := (stdSimplex.face_inter_face _ _).symm

private theorem groupoidHornCover {n : ℕ} (i : Fin (n + 2)) :
    Subcomplex.MulticoequalizerDiagram (ordinalGroupoidHorn.{u} (n + 1) i)
      (fun j : HornIndex i ↦ ordinalGroupoidFace (faceVertices j.1))
      (fun j k : HornIndex i ↦ ordinalGroupoidFace (faceVertices j.1 ∩ faceVertices k.1)) where
  iSup_eq := by
    ext d x
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, j.2, fun k ↦ by
        simpa [ordinalGroupoidFace, faceVertices] using hj k⟩
    · rintro ⟨j, hji, hj⟩
      exact ⟨⟨j, hji⟩, fun k ↦ by simpa [faceVertices] using hj k⟩
  eq_inf j k := by
    ext d x
    change (∀ l : Fin (d.unop.len + 1), (x.obj l).as.down ∈ faceVertices j.1 ∩ faceVertices k.1) ↔
      (∀ l : Fin (d.unop.len + 1), (x.obj l).as.down ∈ faceVertices j.1) ∧
        (∀ l : Fin (d.unop.len + 1), (x.obj l).as.down ∈ faceVertices k.1)
    simp only [Finset.mem_inter, forall_and]

set_option backward.isDefEq.respectTransparency false in
private noncomputable def realizeHornHom {n : ℕ} (i : Fin (n + 2)) :
    ordinalGroupoidRealization.{u}.obj (horn (n + 1) i : SSet.{u}) ⟶
      (ordinalGroupoidHorn (n + 1) i : SSet.{u}) := by
  let hc := standardHornCover.{u} i
  let hg := groupoidHornCover.{u} i
  letI := ordinalGroupoidAdjunction.{u}.leftAdjoint_preservesColimits
  let C := Multicofork.isColimitMapOfPreserves _ ordinalGroupoidRealization hc.isColimit
  let D := hg.multicofork.map Subcomplex.toSSetFunctor
  refine Multicofork.IsColimit.desc C (fun j : HornIndex i ↦ (ordinalGroupoidRealizationFaceIso (faceVertices j.1)).hom ≫ D.π j) ?_
  rintro ⟨j,k⟩
  let hj : faceVertices j.1 ∩ faceVertices k.1 ≤ faceVertices j.1 := Finset.inter_subset_left
  let hk : faceVertices j.1 ∩ faceVertices k.1 ≤ faceVertices k.1 := Finset.inter_subset_right
  change ordinalGroupoidRealization.map (Subcomplex.homOfLE ((stdSimplex.face_le_face_iff _ _).2 hj)) ≫
      (ordinalGroupoidRealizationFaceIso (faceVertices j.1)).hom ≫ D.π j =
    ordinalGroupoidRealization.map (Subcomplex.homOfLE ((stdSimplex.face_le_face_iff _ _).2 hk)) ≫
      (ordinalGroupoidRealizationFaceIso (faceVertices k.1)).hom ≫ D.π k
  simp only [← Category.assoc]
  rw [ordinalGroupoidRealizationFaceIso_naturality hj, ordinalGroupoidRealizationFaceIso_naturality hk, Category.assoc, Category.assoc]
  exact congrArg (fun f ↦ (ordinalGroupoidRealizationFaceIso (faceVertices j.1 ∩ faceVertices k.1)).hom ≫ f)
    (D.condition (j,k))


private theorem faceIso_inv_naturality {n : ℕ} {S T : Finset (Fin (n + 1))} (h : S ≤ T) :
    Subcomplex.homOfLE (ordinalGroupoidFace_mono.{u} h) ≫ (ordinalGroupoidRealizationFaceIso T).inv =
      (ordinalGroupoidRealizationFaceIso S).inv ≫ ordinalGroupoidRealization.map
        (Subcomplex.homOfLE ((stdSimplex.face_le_face_iff S T).2 h)) := by
  apply (cancel_mono (ordinalGroupoidRealizationFaceIso T).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    ordinalGroupoidRealizationFaceIso_naturality h, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private noncomputable def realizeHornInv {n : ℕ} (i : Fin (n + 2)) :
    (ordinalGroupoidHorn.{u} (n + 1) i : SSet.{u}) ⟶
      ordinalGroupoidRealization.obj (horn (n + 1) i : SSet.{u}) := by
  let hc := standardHornCover.{u} i
  let hg := groupoidHornCover.{u} i
  let C := (hc.multicofork.map Subcomplex.toSSetFunctor).map ordinalGroupoidRealization
  refine Multicofork.IsColimit.desc hg.isColimit
    (fun j : HornIndex i ↦ (ordinalGroupoidRealizationFaceIso (faceVertices j.1)).inv ≫ C.π j) ?_
  rintro ⟨j,k⟩
  let hj : faceVertices j.1 ∩ faceVertices k.1 ≤ faceVertices j.1 := Finset.inter_subset_left
  let hk : faceVertices j.1 ∩ faceVertices k.1 ≤ faceVertices k.1 := Finset.inter_subset_right
  change Subcomplex.homOfLE (ordinalGroupoidFace_mono hj) ≫
      (ordinalGroupoidRealizationFaceIso (faceVertices j.1)).inv ≫ C.π j =
    Subcomplex.homOfLE (ordinalGroupoidFace_mono hk) ≫
      (ordinalGroupoidRealizationFaceIso (faceVertices k.1)).inv ≫ C.π k
  simp only [← Category.assoc]
  rw [faceIso_inv_naturality hj, faceIso_inv_naturality hk, Category.assoc, Category.assoc]
  exact congrArg (fun f ↦ (ordinalGroupoidRealizationFaceIso (faceVertices j.1 ∩ faceVertices k.1)).inv ≫ f)
    (C.condition (j,k))

set_option backward.isDefEq.respectTransparency false in
/-- Realizing an ordinary horn gives the union of the corresponding cofaces
in the ordinal-groupoid weight. -/
noncomputable def ordinalGroupoidRealizationHornIso {n : ℕ} (i : Fin (n + 2)) :
    ordinalGroupoidRealization.{u}.obj (horn (n + 1) i : SSet.{u}) ≅
      (ordinalGroupoidHorn (n + 1) i : SSet.{u}) where
  hom := realizeHornHom i
  inv := realizeHornInv i
  hom_inv_id := by
    let hc := standardHornCover.{u} i
    let := ordinalGroupoidAdjunction.{u}.leftAdjoint_preservesColimits
    let C := Multicofork.isColimitMapOfPreserves _ ordinalGroupoidRealization hc.isColimit
    apply Multicofork.IsColimit.hom_ext C
    intro j
    simp only [realizeHornHom, realizeHornInv, Category.assoc, Multicofork.IsColimit.fac_assoc,
      Multicofork.IsColimit.fac, Iso.hom_inv_id_assoc]
    exact (Category.comp_id _).symm
  inv_hom_id := by
    apply Multicofork.IsColimit.hom_ext (groupoidHornCover.{u} i).isColimit
    intro j
    simp only [realizeHornInv, realizeHornHom, Category.assoc, Multicofork.IsColimit.fac_assoc,
      Multicofork.IsColimit.fac, Iso.inv_hom_id_assoc]
    exact (Category.comp_id _).symm


set_option backward.isDefEq.respectTransparency false in
/-- Realization of an ordinary horn inclusion agrees with the actual inclusion
of the ordinal-groupoid horn. -/
theorem ordinalGroupoidRealizationHornIso_hom_ι {n : ℕ} (i : Fin (n + 2)) :
    (ordinalGroupoidRealizationHornIso.{u} i).hom ≫ (ordinalGroupoidHorn (n + 1) i).ι =
      ordinalGroupoidRealization.map (horn (n + 1) i).ι ≫
        (ordinalGroupoidRealizationStdSimplexIso.app ⦋n + 1⦌).hom := by
  let hc := standardHornCover.{u} i
  let hg := groupoidHornCover.{u} i
  let := ordinalGroupoidAdjunction.{u}.leftAdjoint_preservesColimits
  let C := Multicofork.isColimitMapOfPreserves _ ordinalGroupoidRealization hc.isColimit
  apply Multicofork.IsColimit.hom_ext C
  intro j
  simp only [ordinalGroupoidRealizationHornIso, realizeHornHom, Multicofork.IsColimit.fac_assoc, Category.assoc]
  change (ordinalGroupoidRealizationFaceIso (faceVertices j.1)).hom ≫
      Subcomplex.homOfLE (show ordinalGroupoidFace (faceVertices j.1) ≤ ordinalGroupoidHorn (n + 1) i from
        hg.iSup_eq ▸ le_iSup (fun j : HornIndex i ↦ ordinalGroupoidFace (faceVertices j.1)) j) ≫
      (ordinalGroupoidHorn (n + 1) i).ι =
    ordinalGroupoidRealization.map (Subcomplex.homOfLE
      (show stdSimplex.face (faceVertices j.1) ≤ horn (n + 1) i from
        hc.iSup_eq ▸ le_iSup (fun j : HornIndex i ↦ stdSimplex.face (faceVertices j.1)) j)) ≫
      ordinalGroupoidRealization.map (horn (n + 1) i).ι ≫
        (ordinalGroupoidRealizationStdSimplexIso.app ⦋n + 1⦌).hom
  rw [Subcomplex.homOfLE_ι, ordinalGroupoidRealizationFaceIso_hom_ι, ← ordinalGroupoidRealization.map_comp_assoc,
    Subcomplex.homOfLE_ι]

/-- The vertical realization carries every ordinary horn inclusion to a
categorical anodyne extension. -/
theorem ordinalGroupoidRealization_horn_categoricalAnodyne {n : ℕ} (i : Fin (n + 2)) :
    categoricalAnodyneExtensions
      (ordinalGroupoidRealization.{u}.map (horn (n + 1) i).ι) := by
  let a : Arrow.mk (ordinalGroupoidRealization.{u}.map (horn (n + 1) i).ι) ≅
      Arrow.mk (ordinalGroupoidHorn (n + 1) i).ι :=
    Arrow.isoMk (ordinalGroupoidRealizationHornIso i)
      (ordinalGroupoidRealizationStdSimplexIso.app ⦋n + 1⦌)
      (ordinalGroupoidRealizationHornIso_hom_ι i)
  change (monomorphisms SSet ⊓ categoricalEquivalences) _
  exact ((monomorphisms SSet ⊓ categoricalEquivalences).arrow_mk_iso_iff a).2
    (categoricalAnodyneExtensions_ordinalGroupoidHorn i)


/-- The right adjoint of vertical realization carries categorical fibrations
to Kan fibrations. -/
theorem ordinalGroupoidSingular_fibration {A B : SSet.{u}} {p : A ⟶ B}
    (hp : categoricalFibrations p) : HomotopicalAlgebra.Fibration (ordinalGroupoidSingular.map p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro X Y j hj
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  exact (ordinalGroupoidAdjunction.hasLiftingProperty_iff _ _).1
    (hp _ (ordinalGroupoidRealization_horn_categoricalAnodyne (n := n) i))

-- Apply the Kan lifting theorem to the projection from the walking isomorphism.
example :
    HomotopicalAlgebra.Fibration (ordinalGroupoidSingular.map (terminal.from coherentIso.{0})) :=
  ordinalGroupoidSingular_fibration
    (antitone_rlp inf_le_left _ coherentIso.rlp_terminal_from)

end LeanFormalizations.CompleteSegalSpaces
