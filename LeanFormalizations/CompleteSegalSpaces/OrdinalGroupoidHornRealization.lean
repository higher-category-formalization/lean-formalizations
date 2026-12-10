module

public import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidFaceRealization
public import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Realization of horns and boundaries in the ordinal-groupoid weights

The ordinary horn and the ordinal-groupoid horn are colimits of the same
pattern of cofaces and their pairwise intersections. The face comparisons
identify the two diagrams after vertical realization. This identifies the
realized ordinary horn inclusion with an inclusion that is anodyne for
both categorical and ordinary Kan fibrations. Adjunction transfers these
lifts to the vertical singular functor of Riehl–Verity E.2.2(ii).

The same face-cover calculation realizes the boundary inclusion as a
subcomplex inclusion. This gives preservation of simplicial trivial
fibrations by the singular functor.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.CompleteSegalSpaces

private theorem faceIso_inv_naturality {m : ℕ} {S T : Finset (Fin (m + 1))} (h : S ≤ T) :
    Subcomplex.homOfLE (ordinalGroupoidFace_mono.{u} h) ≫ (ordinalGroupoidRealizationFaceIso T).inv =
      (ordinalGroupoidRealizationFaceIso S).inv ≫ ordinalGroupoidRealization.map
        (Subcomplex.homOfLE ((stdSimplex.face_le_face_iff S T).2 h)) := by
  apply (cancel_mono (ordinalGroupoidRealizationFaceIso T).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    ordinalGroupoidRealizationFaceIso_naturality h, Iso.inv_hom_id_assoc]

section FaceCover

variable {n : ℕ} {J : Type*} (faces : J → Finset (Fin (n + 1)))
  {ordinary : (Δ[n] : SSet.{u}).Subcomplex}
  {groupoid : (ordinalGroupoidNerve.{u}.obj ⦋n⦌).Subcomplex}
  (hc : Subcomplex.MulticoequalizerDiagram ordinary
    (fun j : J ↦ stdSimplex.face (faces j))
    (fun j k : J ↦ stdSimplex.face (faces j ∩ faces k)))
  (hg : Subcomplex.MulticoequalizerDiagram groupoid
    (fun j : J ↦ ordinalGroupoidFace (faces j))
    (fun j k : J ↦ ordinalGroupoidFace (faces j ∩ faces k)))

include hc hg

set_option backward.isDefEq.respectTransparency false in
private noncomputable def realizeFaceCoverHom :
    ordinalGroupoidRealization.{u}.obj (ordinary : SSet.{u}) ⟶ (groupoid : SSet.{u}) := by
  letI := ordinalGroupoidAdjunction.{u}.leftAdjoint_preservesColimits
  let C := Multicofork.isColimitMapOfPreserves _ ordinalGroupoidRealization hc.isColimit
  let D := hg.multicofork.map Subcomplex.toSSetFunctor
  refine Multicofork.IsColimit.desc C (fun j : J ↦ (ordinalGroupoidRealizationFaceIso (faces j)).hom ≫ D.π j) ?_
  rintro ⟨j,k⟩
  let hj : faces j ∩ faces k ≤ faces j := Finset.inter_subset_left
  let hk : faces j ∩ faces k ≤ faces k := Finset.inter_subset_right
  change ordinalGroupoidRealization.map (Subcomplex.homOfLE ((stdSimplex.face_le_face_iff _ _).2 hj)) ≫
      (ordinalGroupoidRealizationFaceIso (faces j)).hom ≫ D.π j =
    ordinalGroupoidRealization.map (Subcomplex.homOfLE ((stdSimplex.face_le_face_iff _ _).2 hk)) ≫
      (ordinalGroupoidRealizationFaceIso (faces k)).hom ≫ D.π k
  simp only [← Category.assoc]
  rw [ordinalGroupoidRealizationFaceIso_naturality hj, ordinalGroupoidRealizationFaceIso_naturality hk, Category.assoc, Category.assoc]
  exact congrArg (fun f ↦ (ordinalGroupoidRealizationFaceIso (faces j ∩ faces k)).hom ≫ f)
    (D.condition (j,k))



set_option backward.isDefEq.respectTransparency false in
private noncomputable def realizeFaceCoverInv :
    (groupoid : SSet.{u}) ⟶ ordinalGroupoidRealization.obj (ordinary : SSet.{u}) := by
  let C := (hc.multicofork.map Subcomplex.toSSetFunctor).map ordinalGroupoidRealization
  refine Multicofork.IsColimit.desc hg.isColimit
    (fun j : J ↦ (ordinalGroupoidRealizationFaceIso (faces j)).inv ≫ C.π j) ?_
  rintro ⟨j,k⟩
  let hj : faces j ∩ faces k ≤ faces j := Finset.inter_subset_left
  let hk : faces j ∩ faces k ≤ faces k := Finset.inter_subset_right
  change Subcomplex.homOfLE (ordinalGroupoidFace_mono hj) ≫
      (ordinalGroupoidRealizationFaceIso (faces j)).inv ≫ C.π j =
    Subcomplex.homOfLE (ordinalGroupoidFace_mono hk) ≫
      (ordinalGroupoidRealizationFaceIso (faces k)).inv ≫ C.π k
  simp only [← Category.assoc]
  rw [faceIso_inv_naturality hj, faceIso_inv_naturality hk, Category.assoc, Category.assoc]
  exact congrArg (fun f ↦ (ordinalGroupoidRealizationFaceIso (faces j ∩ faces k)).inv ≫ f)
    (C.condition (j,k))

set_option backward.isDefEq.respectTransparency false in
private noncomputable def faceCoverRealizationIso :
    ordinalGroupoidRealization.{u}.obj (ordinary : SSet.{u}) ≅ (groupoid : SSet.{u}) where
  hom := realizeFaceCoverHom faces hc hg
  inv := realizeFaceCoverInv faces hc hg
  hom_inv_id := by
    let := ordinalGroupoidAdjunction.{u}.leftAdjoint_preservesColimits
    let C := Multicofork.isColimitMapOfPreserves _ ordinalGroupoidRealization hc.isColimit
    apply Multicofork.IsColimit.hom_ext C
    intro j
    simp only [realizeFaceCoverHom, realizeFaceCoverInv, Category.assoc, Multicofork.IsColimit.fac_assoc,
      Multicofork.IsColimit.fac, Iso.hom_inv_id_assoc]
    exact (Category.comp_id _).symm
  inv_hom_id := by
    apply Multicofork.IsColimit.hom_ext hg.isColimit
    intro j
    simp only [realizeFaceCoverInv, realizeFaceCoverHom, Category.assoc, Multicofork.IsColimit.fac_assoc,
      Multicofork.IsColimit.fac, Iso.inv_hom_id_assoc]
    exact (Category.comp_id _).symm


set_option backward.isDefEq.respectTransparency false in
private theorem faceCoverRealizationIso_hom_ι :
    (faceCoverRealizationIso.{u} faces hc hg).hom ≫ groupoid.ι =
      ordinalGroupoidRealization.map ordinary.ι ≫
        (ordinalGroupoidRealizationStdSimplexIso.app ⦋n⦌).hom := by
  let := ordinalGroupoidAdjunction.{u}.leftAdjoint_preservesColimits
  let C := Multicofork.isColimitMapOfPreserves _ ordinalGroupoidRealization hc.isColimit
  apply Multicofork.IsColimit.hom_ext C
  intro j
  simp only [faceCoverRealizationIso, realizeFaceCoverHom, Multicofork.IsColimit.fac_assoc, Category.assoc]
  change (ordinalGroupoidRealizationFaceIso (faces j)).hom ≫
      Subcomplex.homOfLE (show ordinalGroupoidFace (faces j) ≤ groupoid from
        hg.iSup_eq ▸ le_iSup (fun j : J ↦ ordinalGroupoidFace (faces j)) j) ≫
      (groupoid).ι =
    ordinalGroupoidRealization.map (Subcomplex.homOfLE
      (show stdSimplex.face (faces j) ≤ ordinary from
        hc.iSup_eq ▸ le_iSup (fun j : J ↦ stdSimplex.face (faces j)) j)) ≫
      ordinalGroupoidRealization.map (ordinary).ι ≫
        (ordinalGroupoidRealizationStdSimplexIso.app ⦋n⦌).hom
  rw [Subcomplex.homOfLE_ι, ordinalGroupoidRealizationFaceIso_hom_ι, ← ordinalGroupoidRealization.map_comp_assoc,
    Subcomplex.homOfLE_ι]

end FaceCover


private abbrev HornIndex {n : ℕ} (i : Fin (n + 2)) := { j : Fin (n + 2) // j ≠ i }

private def faceVertices {n : ℕ} (j : Fin (n + 1)) : Finset (Fin (n + 1)) := {j}ᶜ

private theorem ordinalGroupoidFace_inter {n : ℕ} (S T : Finset (Fin (n + 1))) :
    ordinalGroupoidFace.{u} (S ∩ T) = ordinalGroupoidFace S ⊓ ordinalGroupoidFace T := by
  ext d x
  change (∀ k : Fin (d.unop.len + 1), (x.obj k).as.down ∈ S ∩ T) ↔
    (∀ k : Fin (d.unop.len + 1), (x.obj k).as.down ∈ S) ∧
      (∀ k : Fin (d.unop.len + 1), (x.obj k).as.down ∈ T)
  simp only [Finset.mem_inter, forall_and]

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
  eq_inf _ _ := ordinalGroupoidFace_inter _ _

/-- Realizing an ordinary horn gives the union of the corresponding cofaces
in the ordinal-groupoid weight. -/
noncomputable def ordinalGroupoidRealizationHornIso {n : ℕ} (i : Fin (n + 2)) :
    ordinalGroupoidRealization.{u}.obj (horn (n + 1) i : SSet.{u}) ≅
      (ordinalGroupoidHorn (n + 1) i : SSet.{u}) :=
  faceCoverRealizationIso (fun j : HornIndex i ↦ faceVertices j.1)
    (standardHornCover i) (groupoidHornCover i)

/-- Realization of an ordinary horn inclusion agrees with the actual inclusion
of the ordinal-groupoid horn. -/
theorem ordinalGroupoidRealizationHornIso_hom_ι {n : ℕ} (i : Fin (n + 2)) :
    (ordinalGroupoidRealizationHornIso.{u} i).hom ≫ (ordinalGroupoidHorn (n + 1) i).ι =
      ordinalGroupoidRealization.map (horn (n + 1) i).ι ≫
        (ordinalGroupoidRealizationStdSimplexIso.app ⦋n + 1⦌).hom :=
  faceCoverRealizationIso_hom_ι (fun j : HornIndex i ↦ faceVertices j.1)
    (standardHornCover i) (groupoidHornCover i)

private noncomputable def ordinalGroupoidRealizationHornArrowIso {n : ℕ} (i : Fin (n + 2)) :
    Arrow.mk (ordinalGroupoidRealization.{u}.map (horn (n + 1) i).ι) ≅
      Arrow.mk (ordinalGroupoidHorn (n + 1) i).ι :=
  Arrow.isoMk (ordinalGroupoidRealizationHornIso i)
    (ordinalGroupoidRealizationStdSimplexIso.app ⦋n + 1⦌)
    (ordinalGroupoidRealizationHornIso_hom_ι i)

/-- The vertical realization carries every ordinary horn inclusion to a
categorical anodyne extension. -/
theorem ordinalGroupoidRealization_horn_categoricalAnodyne {n : ℕ} (i : Fin (n + 2)) :
    categoricalAnodyneExtensions
      (ordinalGroupoidRealization.{u}.map (horn (n + 1) i).ι) := by
  change (monomorphisms SSet ⊓ categoricalEquivalences) _
  exact ((monomorphisms SSet ⊓ categoricalEquivalences).arrow_mk_iso_iff
    (ordinalGroupoidRealizationHornArrowIso i)).2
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

/-- The realization of every ordinary horn inclusion is anodyne for the
Kan lifting property. -/
theorem ordinalGroupoidRealization_horn_anodyne {n : ℕ} (i : Fin (n + 2)) :
    anodyneExtensions (ordinalGroupoidRealization.{u}.map (horn (n + 1) i).ι) := by
  exact (anodyneExtensions.arrow_mk_iso_iff (ordinalGroupoidRealizationHornArrowIso i)).2
    (anodyneExtensions_ordinalGroupoidHorn i)

/-- Ordinal-groupoid singularization also preserves ordinary Kan fibrations. -/
theorem ordinalGroupoidSingular_fibration_of_fibration {A B : SSet.{u}} {p : A ⟶ B}
    [HomotopicalAlgebra.Fibration p] :
    HomotopicalAlgebra.Fibration (ordinalGroupoidSingular.map p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro X Y j hj
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  exact (ordinalGroupoidAdjunction.hasLiftingProperty_iff _ _).1
    (ordinalGroupoidRealization_horn_anodyne i p ((HomotopicalAlgebra.fibration_iff p).1 inferInstance))

-- The outer two-horn lifts after realization against ordinary Kan fibrations.
example : anodyneExtensions
    (ordinalGroupoidRealization.{0}.map (horn 2 (0 : Fin 3)).ι) :=
  ordinalGroupoidRealization_horn_anodyne 0

/-- The union of all cofaces of the ordinal-groupoid weight. -/
def ordinalGroupoidBoundary (n : ℕ) : (ordinalGroupoidNerve.{u}.obj ⦋n⦌).Subcomplex :=
  ⨆ i : Fin (n + 1), ordinalGroupoidFace (faceVertices i)

private theorem standardBoundaryCover (n : ℕ) :
    Subcomplex.MulticoequalizerDiagram (boundary.{u} n)
      (fun i : Fin (n + 1) ↦ stdSimplex.face (faceVertices i))
      (fun i j : Fin (n + 1) ↦ stdSimplex.face (faceVertices i ∩ faceVertices j)) where
  iSup_eq := (boundary_eq_iSup _).symm
  eq_inf _ _ := (stdSimplex.face_inter_face _ _).symm

private theorem groupoidBoundaryCover (n : ℕ) :
    Subcomplex.MulticoequalizerDiagram (ordinalGroupoidBoundary.{u} n)
      (fun i : Fin (n + 1) ↦ ordinalGroupoidFace (faceVertices i))
      (fun i j : Fin (n + 1) ↦ ordinalGroupoidFace (faceVertices i ∩ faceVertices j)) where
  iSup_eq := rfl
  eq_inf _ _ := ordinalGroupoidFace_inter _ _

/-- Realization sends the standard simplex boundary to the union of all its
ordinal-groupoid cofaces. -/
noncomputable def ordinalGroupoidRealizationBoundaryIso (n : ℕ) :
    ordinalGroupoidRealization.obj (boundary.{u} n : SSet.{u}) ≅ (ordinalGroupoidBoundary n : SSet.{u}) :=
  faceCoverRealizationIso _ (standardBoundaryCover n) (groupoidBoundaryCover n)

/-- The boundary comparison commutes with the actual inclusion into the full weight. -/
theorem ordinalGroupoidRealizationBoundaryIso_hom_ι (n : ℕ) :
    (ordinalGroupoidRealizationBoundaryIso.{u} n).hom ≫ (ordinalGroupoidBoundary n).ι =
      ordinalGroupoidRealization.map (boundary n).ι ≫
        (ordinalGroupoidRealizationStdSimplexIso.app ⦋n⦌).hom :=
  faceCoverRealizationIso_hom_ι _ (standardBoundaryCover n) (groupoidBoundaryCover n)

/-- The vertical realization of each ordinary boundary inclusion is a monomorphism. -/
theorem ordinalGroupoidRealization_boundary_mono (n : ℕ) :
    Mono (ordinalGroupoidRealization.{u}.map (boundary n).ι) := by
  let e : Arrow.mk (ordinalGroupoidRealization.{u}.map (boundary n).ι) ≅
      Arrow.mk (ordinalGroupoidBoundary n).ι :=
    Arrow.isoMk (ordinalGroupoidRealizationBoundaryIso n)
      (ordinalGroupoidRealizationStdSimplexIso.app ⦋n⦌)
      (ordinalGroupoidRealizationBoundaryIso_hom_ι n)
  exact ((monomorphisms SSet).arrow_mk_iso_iff e).2 (monomorphisms.infer_property _)

/-- The vertical singular functor carries simplicial trivial fibrations to
simplicial trivial fibrations. -/
theorem ordinalGroupoidSingular_rlp_monomorphisms {A B : SSet.{u}} {p : A ⟶ B}
    (hp : (monomorphisms SSet).rlp p) :
    (monomorphisms SSet).rlp (ordinalGroupoidSingular.map p) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact (ordinalGroupoidAdjunction.hasLiftingProperty_iff _ _).1
    (hp _ (ordinalGroupoidRealization_boundary_mono n))

-- The full coface cover in degree zero gives the empty subcomplex.
example : ordinalGroupoidBoundary.{u} 0 = ⊥ := by
  ext d x
  simp only [ordinalGroupoidBoundary, Subfunctor.iSup_obj, Set.mem_iUnion,
    Subfunctor.bot_obj, Set.mem_empty_iff_false, iff_false]
  rintro ⟨j, hj⟩
  let vertex : Fin 1 := (x.obj 0).as.down
  exact (Finset.mem_compl.1 (hj 0)) (Finset.mem_singleton.2 (show vertex = j from Subsingleton.elim _ _))

-- Apply the Kan lifting theorem to the projection from the walking isomorphism.
example :
    HomotopicalAlgebra.Fibration (ordinalGroupoidSingular.map (terminal.from coherentIso.{0})) :=
  ordinalGroupoidSingular_fibration
    (antitone_rlp inf_le_left _ coherentIso.rlp_terminal_from)

end LeanFormalizations.CompleteSegalSpaces
