module

public import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidAdjunction
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Realization of simplex faces in the ordinal-groupoid weights

A face of the standard simplex realizes to the subcomplex of the
ordinal-groupoid weight on the same vertex set. The comparison is over the
full weight, so it commutes with all inclusions of faces, including
intersections of cofaces. This computes faces for the vertical weights in
Riehl–Verity, *Elements of ∞-Category Theory*, E.2.2(ii).
-/

public section

open CategoryTheory Functor Limits Opposite
open SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- The subcomplex of the ordinal-groupoid simplex whose vertices belong to
the chosen set. -/
@[expose]
def ordinalGroupoidFace {n : ℕ} (S : Finset (Fin (n + 1))) :
    (ordinalGroupoidNerve.{u}.obj ⦋n⦌).Subcomplex where
  obj d := { x | ∀ k : Fin (d.unop.len + 1), (x.obj k).as.down ∈ S }
  map f _ hx := fun k ↦ hx (f.unop.toOrderHom k)

private def faceIndex {n m : ℕ} {S : Finset (Fin (n + 1))} (e : Fin (m + 1) ≃o S) :
    ⦋m⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ((OrderHom.Subtype.val (· ∈ S)).comp e.toOrderEmbedding.toOrderHom)

private theorem groupoidNerve_map_mono {a b : SimplexCategory} (θ : a ⟶ b) [Mono θ] :
    Mono (ordinalGroupoidNerve.{u}.map θ) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  apply (mono_iff_injective _).2
  intro x y h
  refine CategoryTheory.Functor.ext (fun k ↦ ?_)
  apply Codiscrete.ext
  apply ULift.ext
  exact (SimplexCategory.mono_iff_injective.1 inferInstance)
    (congrArg (fun z ↦ (z.obj k).as.down) h)

private theorem ordinalGroupoidFace_range {n m : ℕ} {S : Finset (Fin (n + 1))}
    (e : Fin (m + 1) ≃o S) :
    Subcomplex.range (ordinalGroupoidNerve.{u}.map (faceIndex e)) = ordinalGroupoidFace S := by
  ext d x
  constructor
  · rintro ⟨y, rfl⟩ k
    exact (e (y.obj k).as.down).2
  · intro hx
    let a := Codiscrete.functor (fun k ↦ ULift.up (e.symm ⟨(x.obj k).as.down, hx k⟩))
    refine ⟨a, CategoryTheory.Functor.ext (fun k ↦ ?_)⟩
    exact congrArg (fun r : S ↦ Codiscrete.mk (ULift.up (r : Fin (n + 1))))
      (e.apply_symm_apply ⟨(x.obj k).as.down, hx k⟩)

private noncomputable def ordinalGroupoidFaceIndexIso {n m : ℕ} {S : Finset (Fin (n + 1))}
    (e : Fin (m + 1) ≃o S) :
    ordinalGroupoidNerve.{u}.obj ⦋m⦌ ≅ (ordinalGroupoidFace S : SSet.{u}) := by
  letI : Mono (faceIndex e) := (SimplexCategory.mono_iff_injective.2
    (Subtype.val_injective.comp e.injective))
  letI := groupoidNerve_map_mono.{u} (faceIndex e)
  exact asIso (Subcomplex.toRange (ordinalGroupoidNerve.map (faceIndex e))) ≪≫
    Subcomplex.toSSetFunctor.mapIso (eqToIso (ordinalGroupoidFace_range e))

private theorem ordinalGroupoidFaceIndexIso_hom_ι {n m : ℕ} {S : Finset (Fin (n + 1))}
    (e : Fin (m + 1) ≃o S) :
    (ordinalGroupoidFaceIndexIso.{u} e).hom ≫ (ordinalGroupoidFace S).ι =
      ordinalGroupoidNerve.map (faceIndex e) := by
  change (Subcomplex.toRange (ordinalGroupoidNerve.map (faceIndex e)) ≫
    Subcomplex.homOfLE (ordinalGroupoidFace_range.{u} e).le) ≫ (ordinalGroupoidFace S).ι = _
  rw [Category.assoc, Subcomplex.homOfLE_ι, Subcomplex.toRange_ι]


private def stdFaceIso {n m : ℕ} {S : Finset (Fin (n + 1))} (e : Fin (m + 1) ≃o S) :
    (Δ[m] : SSet.{u}) ≅ (stdSimplex.face S : SSet.{u}) :=
  stdSimplex.isoOfRepresentableBy (stdSimplex.faceRepresentableBy _ _ e)

private theorem stdFaceIso_hom_ι {n m : ℕ} {S : Finset (Fin (n + 1))}
    (e : Fin (m + 1) ≃o S) :
    (stdFaceIso.{u} e).hom ≫ (stdSimplex.face S).ι = SSet.stdSimplex.map (faceIndex e) :=
  rfl

private noncomputable def realizationIsoOfOrderIso {n m : ℕ} {S : Finset (Fin (n + 1))}
    (e : Fin (m + 1) ≃o S) :
    ordinalGroupoidRealization.{u}.obj (stdSimplex.face S : SSet.{u}) ≅ (ordinalGroupoidFace S : SSet.{u}) :=
  ordinalGroupoidRealization.mapIso (stdFaceIso e).symm ≪≫
    ordinalGroupoidRealizationStdSimplexIso.app ⦋m⦌ ≪≫ ordinalGroupoidFaceIndexIso e

private theorem realizationIsoOfOrderIso_hom_ι {n m : ℕ} {S : Finset (Fin (n + 1))}
    (e : Fin (m + 1) ≃o S) :
    (realizationIsoOfOrderIso.{u} e).hom ≫ (ordinalGroupoidFace S).ι =
      ordinalGroupoidRealization.map (stdSimplex.face S).ι ≫
        (ordinalGroupoidRealizationStdSimplexIso.app ⦋n⦌).hom := by
  simp only [realizationIsoOfOrderIso, Iso.trans_hom, Category.assoc, ordinalGroupoidFaceIndexIso_hom_ι]
  change ordinalGroupoidRealization.map (stdFaceIso e).inv ≫
    ordinalGroupoidRealizationStdSimplexIso.hom.app ⦋m⦌ ≫ ordinalGroupoidNerve.map (faceIndex e) =
    ordinalGroupoidRealization.map (stdSimplex.face S).ι ≫
      ordinalGroupoidRealizationStdSimplexIso.hom.app ⦋n⦌
  rw [← ordinalGroupoidRealizationStdSimplexIso.hom.naturality (faceIndex e)]
  change ordinalGroupoidRealization.map (stdFaceIso e).inv ≫
    ordinalGroupoidRealization.map (stdSimplex.map (faceIndex e)) ≫
    ordinalGroupoidRealizationStdSimplexIso.hom.app ⦋n⦌ = _
  rw [← ordinalGroupoidRealization.map_comp_assoc, ← stdFaceIso_hom_ι,
    Iso.inv_hom_id_assoc]

private theorem ordinalGroupoidFace_empty (n : ℕ) :
    ordinalGroupoidFace.{u} (∅ : Finset (Fin (n + 1))) = ⊥ := by
  ext d x
  constructor
  · intro h
    exact Finset.notMem_empty _ (h 0) |>.elim
  · exact False.elim

private noncomputable def realizationEmptyFaceIso (n : ℕ) :
    ordinalGroupoidRealization.{u}.obj (stdSimplex.face (∅ : Finset (Fin (n + 1))) : SSet.{u}) ≅
      (ordinalGroupoidFace (∅ : Finset (Fin (n + 1))) : SSet.{u}) := by
  letI := ordinalGroupoidAdjunction.{u}.leftAdjoint_preservesColimits
  let fac : IsInitial (stdSimplex.face.{u} (∅ : Finset (Fin (n + 1))) : SSet.{u}) := by
    rw [stdSimplex.face_empty]
    exact Subcomplex.isInitialBot
  let gf : IsInitial (ordinalGroupoidFace.{u} (∅ : Finset (Fin (n + 1))) : SSet.{u}) := by
    rw [ordinalGroupoidFace_empty]
    exact Subcomplex.isInitialBot
  exact (fac.isInitialObj ordinalGroupoidRealization).uniqueUpToIso gf


/-- The realization of an ordinary simplex face is the corresponding subcomplex
of the ordinal-groupoid weight. -/
noncomputable def ordinalGroupoidRealizationFaceIso {n : ℕ} (S : Finset (Fin (n + 1))) :
    ordinalGroupoidRealization.{u}.obj (stdSimplex.face S : SSet.{u}) ≅ (ordinalGroupoidFace S : SSet.{u}) :=
  if h : S.card = 0 then
    (Finset.card_eq_zero.mp h).symm ▸ realizationEmptyFaceIso n
  else
    realizationIsoOfOrderIso (monoEquivOfFin S (k := S.card - 1 + 1) (by
      rw [Fintype.card_coe]
      omega))

/-- Under the comparison, realization of the ordinary face inclusion is the
ordinal-groupoid face inclusion. -/
theorem ordinalGroupoidRealizationFaceIso_hom_ι {n : ℕ} (S : Finset (Fin (n + 1))) :
    (ordinalGroupoidRealizationFaceIso.{u} S).hom ≫ (ordinalGroupoidFace S).ι =
      ordinalGroupoidRealization.map (stdSimplex.face S).ι ≫
        (ordinalGroupoidRealizationStdSimplexIso.app ⦋n⦌).hom := by
  by_cases h : S.card = 0
  · obtain rfl := Finset.card_eq_zero.mp h
    let := ordinalGroupoidAdjunction.{u}.leftAdjoint_preservesColimits
    have fac : IsInitial (stdSimplex.face.{u} (∅ : Finset (Fin (n + 1))) : SSet.{u}) := by
      rw [stdSimplex.face_empty]
      exact Subcomplex.isInitialBot
    exact (fac.isInitialObj ordinalGroupoidRealization).hom_ext _ _
  · rw [ordinalGroupoidRealizationFaceIso, dite_eq_right h]
    exact realizationIsoOfOrderIso_hom_ι _

/-- Inclusion of vertex sets induces inclusion of ordinal-groupoid faces. -/
theorem ordinalGroupoidFace_mono {n : ℕ} {S T : Finset (Fin (n + 1))} (h : S ≤ T) :
    ordinalGroupoidFace.{u} S ≤ ordinalGroupoidFace T := by
  intro d x hx k
  exact h (hx k)

/-- The realization comparisons commute with inclusions of faces. -/
theorem ordinalGroupoidRealizationFaceIso_naturality {n : ℕ} {S T : Finset (Fin (n + 1))} (h : S ≤ T) :
    ordinalGroupoidRealization.{u}.map (Subcomplex.homOfLE ((stdSimplex.face_le_face_iff S T).2 h)) ≫
      (ordinalGroupoidRealizationFaceIso T).hom =
    (ordinalGroupoidRealizationFaceIso S).hom ≫ Subcomplex.homOfLE (ordinalGroupoidFace_mono h) := by
  apply (cancel_mono (ordinalGroupoidFace T).ι).1
  rw [Category.assoc, Category.assoc, ordinalGroupoidRealizationFaceIso_hom_ι, Subcomplex.homOfLE_ι,
    ordinalGroupoidRealizationFaceIso_hom_ι, ← ordinalGroupoidRealization.map_comp_assoc, Subcomplex.homOfLE_ι]

-- The intersection of cofaces omitting vertices zero and one in degree three
-- retains the edge on vertices two and three.
example :
    let intersection : Finset (Fin 4) := {0, 1}ᶜ
    let face : Finset (Fin 4) := {0}ᶜ
    let subset : intersection ≤ face := by decide
    ordinalGroupoidRealization.{0}.map
        (Subcomplex.homOfLE ((stdSimplex.face_le_face_iff intersection face).2 subset)) ≫
        (ordinalGroupoidRealizationFaceIso face).hom =
      (ordinalGroupoidRealizationFaceIso intersection).hom ≫
        Subcomplex.homOfLE (ordinalGroupoidFace_mono subset) := by
  dsimp only
  exact ordinalGroupoidRealizationFaceIso_naturality (by decide)

end LeanFormalizations.CompleteSegalSpaces
