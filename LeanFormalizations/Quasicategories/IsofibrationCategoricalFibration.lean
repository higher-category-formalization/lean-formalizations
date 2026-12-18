module

public import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
public import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
public import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction

import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.InternalHomPushout
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Isofibrations over quasicategories are categorical fibrations

An isofibration over a quasicategory lifts against every categorical
anodyne extension. Its Leibniz cotensor with such an extension is both
an isofibration and a categorical equivalence. The map on equivalence
cores then lifts every monomorphism, so each vertex of the pullback
lifts to the full function space. The two projections of this vertex
encode the two triangles of the original square.

See Riehl–Verity, *Elements of ∞-Category Theory*, D.5.2(ii) and 1.1.25–27.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty Opposite
open scoped Simplicial

universe u

namespace SSet

open LeanFormalizations.Quasicategories

variable {A B X Y : SSet.{u}} {i : A ⟶ B} {p : X ⟶ Y}

/-- Lifting monomorphisms on equivalence cores gives surjectivity on
vertices of the original map. -/
theorem surjective_zero_of_rlp_monomorphisms_equivalenceCoreMap
    (h : (monomorphisms SSet).rlp (equivalenceCoreMap p)) :
    Function.Surjective (p.app (op ⦋0⦌)) := by
  obtain ⟨sec, _, hs, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms h
  intro y
  let T := (Δ[0] : SSet.{u})
  let : T.KanComplex := kanComplex_standardPoint
  let E := equivalenceCoreLiftEquiv T Y
  let l := E.symm (yonedaEquiv.symm y)
  let v := l ≫ sec ≫ (equivalenceCore X).ι
  have hv : v ≫ p = yonedaEquiv.symm y := by
    simp only [v, Category.assoc, ← equivalenceCoreMap_ι]
    rw [reassoc_of% hs]
    exact E.apply_symm_apply _
  refine ⟨yonedaEquiv v, ?_⟩
  rw [← yonedaEquiv_comp, hv, Equiv.apply_symm_apply]

/-- A vertex of the Leibniz cotensor target is a square. A preimage
vertex determines a diagonal satisfying both triangle equations. -/
theorem hasLiftingProperty_of_surjective_leibnizCotensor_zero
    (R : internalHom.PullbackObjObj i p) (h : Function.Surjective (R.π.app (op ⦋0⦌))) :
    HasLiftingProperty i p := by
  constructor
  intro a b sq
  have hw : functionSpaceDiagramPoint a ≫ (ihom A).map p =
      functionSpaceDiagramPoint b ≫ (pre i).app Y := by
    apply yonedaEquiv.injective
    simp only [yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply,
      functionSpaceVertexEquiv_post, functionSpaceVertexEquiv_pre, sq.w]
  let z := R.isPullback.lift (functionSpaceDiagramPoint a) (functionSpaceDiagramPoint b) hw
  have h₁ : z ≫ R.fst = functionSpaceDiagramPoint a := R.isPullback.lift_fst _ _ _
  have h₂ : z ≫ R.snd = functionSpaceDiagramPoint b := R.isPullback.lift_snd _ _ _
  obtain ⟨x, hx⟩ := h (yonedaEquiv z)
  change ((ihom B).obj X) _⦋0⦌ at x
  refine CommSq.HasLift.mk' ⟨(functionSpaceVertexEquiv B X).symm x,
    (functionSpaceVertexEquiv A X).injective ?_, (functionSpaceVertexEquiv B Y).injective ?_⟩
  · rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
    change ((internalHom.map i.op).app X).app (op ⦋0⦌) x = _
    rw [← R.π_fst]
    refine (congrArg (R.fst.app (op ⦋0⦌) ·) hx).trans ?_
    rw [← yonedaEquiv_comp, h₁]
    exact Equiv.apply_symm_apply _ _
  · rw [← functionSpaceVertexEquiv_post, Equiv.apply_symm_apply]
    change ((internalHom.obj (op B)).map p).app (op ⦋0⦌) x = _
    rw [← R.π_snd]
    refine (congrArg (R.snd.app (op ⦋0⦌) ·) hx).trans ?_
    rw [← yonedaEquiv_comp, h₂]
    exact Equiv.apply_symm_apply _ _

/-- For any map between quasicategories, the Leibniz cotensor along
a categorical anodyne extension is a categorical equivalence. -/
theorem categoricalAnodyneExtensions.categoricalEquivalence_leibnizCotensor
    [X.Quasicategory] [Y.Quasicategory] (hi : categoricalAnodyneExtensions i)
    (R : internalHom.PullbackObjObj i p) : categoricalEquivalences R.π := by
  have hfst : (monomorphisms SSet).rlp R.fst :=
    (monomorphisms SSet).rlp.of_isPullback R.isPullback.flip hi.rlp_pre
  apply categoricalEquivalences.of_postcomp R.π R.fst
    (categoricalEquivalence_of_rlp_monomorphisms hfst)
  rw [R.π_fst]
  exact categoricalEquivalence_of_rlp_monomorphisms hi.rlp_pre

/-- For an isofibration over a quasicategory and a categorical anodyne
extension, the core map of the Leibniz cotensor lifts every monomorphism. -/
theorem quasicategoryIsofibrations.rlp_equivalenceCoreMap_leibnizCotensor [Y.Quasicategory]
    (hp : quasicategoryIsofibrations p) (hi : categoricalAnodyneExtensions i)
    (R : internalHom.PullbackObjObj i p) :
    (monomorphisms SSet).rlp (equivalenceCoreMap R.π) := by
  let : InnerFibration p := ((quasicategoryIsofibrations_iff p).1 hp).1
  let : X.Quasicategory := quasicategory_of_innerFibration p
  let : Mono i := hi.1
  let : ((internalHom.obj (op A)).obj X).Quasicategory :=
    inferInstanceAs ((ihom A).obj X).Quasicategory
  let : R.pt.Quasicategory := (quasicategory_and_isofibration_of_isPullback R.isPullback.flip
    (quasicategoryIsofibrations_pre_of_mono i Y)).1
  exact rlp_monomorphisms_equivalenceCoreMap_of_categoricalEquivalences
    (quasicategoryIsofibrations_leibnizCotensor hp R)
    (hi.categoricalEquivalence_leibnizCotensor R)

/-- An isofibration over a quasicategory lifts against every categorical
anodyne extension. The domain is a quasicategory by inner fibrancy. -/
theorem categoricalFibrations_of_quasicategoryIsofibrations [Y.Quasicategory]
    (hp : quasicategoryIsofibrations p) : categoricalFibrations p := by
  intro A B i hi
  let R := Functor.PullbackObjObj.ofHasPullback internalHom i p
  exact hasLiftingProperty_of_surjective_leibnizCotensor_zero R
    (surjective_zero_of_rlp_monomorphisms_equivalenceCoreMap
      (hp.rlp_equivalenceCoreMap_leibnizCotensor hi R))

/-- Over a quasicategory the categorical fibrations are exactly the
quasicategory isofibrations. -/
theorem categoricalFibrations_iff_quasicategoryIsofibrations (p : X ⟶ Y) [Y.Quasicategory] :
    categoricalFibrations p ↔ quasicategoryIsofibrations p :=
  ⟨categoricalFibrations_le_quasicategoryIsofibrations p,
    categoricalFibrations_of_quasicategoryIsofibrations⟩

/-- HTT Corollary 2.4.6.5. Over a quasicategory, a categorical fibration
is an inner fibration that lifts equivalence edges from prescribed sources. -/
theorem categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges (p : X ⟶ Y)
    [Y.Quasicategory] :
    categoricalFibrations p ↔ InnerFibration p ∧ LiftsEquivalenceEdges p :=
  (categoricalFibrations_iff_quasicategoryIsofibrations p).trans
    (quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges p)

-- Lift the walking isomorphism and its forward edge along a nonmonic
-- projection, starting at either object in the walking-arrow factor.
example :
    let I := coherentIso.{0}
    let D := nerve (Fin 2)
    let X := I ⨯ D
    let p : X ⟶ I := prod.fst
    let i := coherentIso.sourceInclusion.{0}
    let a := fun k : Fin 2 ↦ prod.lift i (yonedaEquiv.symm (nerveEquiv.symm k))
    let e : (Δ[1] : SSet.{0}) ⟶ I := SSet.yonedaEquiv.symm coherentIso.hom.edge
    ¬ Mono p ∧ categoricalFibrations p ∧ categoricalAnodyneExtensions i ∧
      ¬ innerAnodyneExtensions i ∧
      (∀ k : Fin 2, ∃ l : I ⟶ X, i ≫ l = a k ∧ l ≫ p = 𝟙 I) ∧
      (∀ k : Fin 2, ∃ l : (Δ[1] : SSet.{0}) ⟶ X,
        SSet.stdSimplex.δ (1 : Fin 2) ≫ l = a k ∧ l ≫ p = e ∧
          Nonempty (Edge.mk' (SSet.yonedaEquiv l)).InvStruct) := by
  intro I D X p i a e
  have hp : quasicategoryIsofibrations p :=
    quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' I D).flip
      (quasicategoryIsofibrations_terminal_from D)
  have hi : categoricalAnodyneExtensions i :=
    ⟨stdSimplex.isTerminalObj₀.mono_from _, coherentIso.categoricalEquivalence_sourceInclusion⟩
  have hf (k : Fin 2) : a k ≫ p = i := prod.lift_fst _ _
  have hcat := categoricalFibrations_of_quasicategoryIsofibrations hp
  refine ⟨?_, hcat, hi, coherentIso.not_innerAnodyne_sourceInclusion, ?_, ?_⟩
  · intro hm
    have h : a 0 = a 1 := (cancel_mono p).1 ((hf 0).trans (hf 1).symm)
    have he := congrArg (· ≫ (prod.snd : X ⟶ D)) h
    have hg (k : Fin 2) : a k ≫ (prod.snd : X ⟶ D) =
        yonedaEquiv.symm (nerveEquiv.symm k) := prod.lift_snd _ _
    rw [hg, hg] at he
    exact (show (0 : Fin 2) ≠ 1 by decide)
      (nerveEquiv.symm.injective (yonedaEquiv.symm.injective he))
  · intro k
    let : HasLiftingProperty i p := hcat i hi
    have sq : CommSq (a k) i p (𝟙 I) := ⟨(hf k).trans (Category.comp_id _).symm⟩
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  · intro k
    have he : SSet.stdSimplex.δ (1 : Fin 2) ≫ e = i := by
      dsimp only [e, i]
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq,
        coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_symm_zero]
    exact ((categoricalFibrations_iff_innerFibration_and_liftsEquivalenceEdges p).1 hcat).2
      (a k) e ((hf k).trans he.symm)
        ⟨coherentIso.invStructHom.ofEq ((Equiv.apply_symm_apply _ _).symm)⟩

-- The source inclusion misses the other endpoint of this equivalence.
example : ¬ LiftsEquivalenceEdges coherentIso.sourceInclusion.{u} := by
  intro h
  let e : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.hom.edge
  have hSource : SSet.stdSimplex.δ (1 : Fin 2) ≫ e = coherentIso.sourceInclusion := by
    dsimp only [e]
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq,
      coherentIso.sourceInclusion_eq_const, SSet.yonedaEquiv_symm_zero]
  obtain ⟨l, -, hl, -⟩ := h (𝟙 _) e (by rw [Category.id_comp, hSource])
    ⟨coherentIso.invStructHom.ofEq ((Equiv.apply_symm_apply _ _).symm)⟩
  have hEndpoint : (SSet.stdSimplex.δ (0 : Fin 2) ≫ l) ≫ coherentIso.sourceInclusion =
      SSet.yonedaEquiv.symm coherentIso.x₁ := by
    rw [Category.assoc, hl, show e = SSet.yonedaEquiv.symm coherentIso.hom.edge from rfl,
      SSet.stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq]
  rw [stdSimplex.isTerminalObj₀.hom_ext (SSet.stdSimplex.δ (0 : Fin 2) ≫ l) (𝟙 _),
    Category.id_comp] at hEndpoint
  have hVertices : coherentIso.x₀.{u} = coherentIso.x₁ := by
    apply SSet.yonedaEquiv.symm.injective
    rw [SSet.yonedaEquiv_symm_zero, ← coherentIso.sourceInclusion_eq_const]
    exact hEndpoint
  exact Bool.false_ne_true (congrArg
    (fun x : coherentIso.{u} _⦋0⦌ ↦ WalkingIso.equivBool (x.obj 0)) hVertices)

end SSet
