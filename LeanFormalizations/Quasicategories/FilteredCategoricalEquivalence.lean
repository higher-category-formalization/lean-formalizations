module

public import LeanFormalizations.Quasicategories.CategoricalInverses
public import LeanFormalizations.Quasicategories.FilteredDiagrams

import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
import LeanFormalizations.Quasicategories.SimplicialJoinUnit
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# Categorical invariance of filteredness

A cone whose restriction is isomorphic to a prescribed diagram can be adjusted
by lifting the coherent isomorphism along the actual restriction map. This lets
us transport cones across categorical equivalences using the bijections on
isomorphism classes in function quasicategories (HTT Remark 5.3.1.11).
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

-- An edge selected in the category of edge classes still represents the
-- given arrow in the ordinary homotopy category. For composites, realize
-- the equality of edge classes by the corresponding two-simplex.
private theorem homMk_eq_of_toEdgeHomotopyCategory {Q : SSet.{u}} [Q.Quasicategory]
    {x y : Q.HomotopyCategory} (f : x ⟶ y)
    (a : Truncated.Edge x.as.as y.as.as)
    (ha : Truncated.HomotopyCategory₂.homMk a = (toEdgeHomotopyCategory Q).map f) :
    Truncated.HomotopyCategory.homMk a = f := by
  induction f using Truncated.HomotopyCategory.hom_rec with
  | homMk b =>
    have hb : (toEdgeHomotopyCategory Q).map (Truncated.HomotopyCategory.homMk b) =
        Truncated.HomotopyCategory₂.homMk b := by
      exact Truncated.HomotopyCategory.lift_map_homMk _ _
        (fun x ↦ Truncated.HomotopyCategory₂.homMk_id (.mk x))
        (fun t ↦ t.homotopyCategory₂_fac) b
    rw [hb] at ha
    have h : Truncated.HomotopicL a b := Quotient.exact ha
    exact ((congrArg (Truncated.HomotopyCategory.homMk a ≫ ·)
      (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).symm.trans
        (Truncated.HomotopyCategory.homMk_comp_homMk h.some)
  | comp f g ih jh =>
    obtain ⟨b, hb⟩ := Truncated.HomotopyCategory₂.homMk_surjective
      ((toEdgeHomotopyCategory Q).map f)
    obtain ⟨c, hc⟩ := Truncated.HomotopyCategory₂.homMk_surjective
      ((toEdgeHomotopyCategory Q).map g)
    rw [Functor.map_comp, ← hb, ← hc] at ha
    have h := Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac ha.symm
    exact (Truncated.HomotopyCategory.homMk_comp_homMk h).symm.trans
      (congrArg₂ (· ≫ ·) (ih b hb) (jh c hc))

/-- A coherent interval whose distinguished edge represents the given
isomorphism, with the specified endpoints. -/
theorem exists_coherentIso_representing_iso {Q : SSet.{u}} [Q.Quasicategory]
    {x y : Q _⦋0⦌} (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    ∃ (h : coherentIso.{u} ⟶ Q)
      (h₀ : h.app (op ⦋0⦌) coherentIso.x₀ = x) (h₁ : h.app (op ⦋0⦌) coherentIso.x₁ = y),
      HomotopyCategory.homMk ((coherentIso.hom.map h).ofEq h₀ h₁) = e.hom := by
  let F := toEdgeHomotopyCategory Q
  obtain ⟨a, ha⟩ := Truncated.HomotopyCategory₂.homMk_surjective (F.map e.hom)
  let edge : Edge x y := Edge.ofTruncated a
  have hIso : IsIso (Truncated.HomotopyCategory₂.homMk edge.toTruncated) := by
    change IsIso (Truncated.HomotopyCategory₂.homMk a)
    rw [ha]
    exact (F.mapIso e).isIso_hom
  let f := yonedaEquiv.symm edge.edge
  have hInv : Nonempty (Edge.mk' (yonedaEquiv f)).InvStruct :=
    ⟨((edge_invStruct_iff_isIso₂ edge).2 hIso).some.ofEq (Equiv.apply_symm_apply _ _).symm⟩
  obtain ⟨h, hh⟩ := (nonempty_invStruct_iff_exists_coherentIso_extension f).1 hInv
  have hEdge : (coherentIso.hom.map h).edge = edge.edge := by
    apply (SSet.yonedaEquiv (X := Q) (n := ⦋1⦌)).symm.injective
    change SSet.yonedaEquiv.symm (h.app _ coherentIso.hom.edge) = f
    rw [← yonedaEquiv_symm_comp, hh]
  have h₀ := (coherentIso.hom.map h).src_eq.symm.trans ((congrArg (Q.δ 1) hEdge).trans edge.src_eq)
  have h₁ := (coherentIso.hom.map h).tgt_eq.symm.trans ((congrArg (Q.δ 0) hEdge).trans edge.tgt_eq)
  refine ⟨h, h₀, h₁, ?_⟩
  rw [show (coherentIso.hom.map h).ofEq h₀ h₁ = edge from Edge.ext hEdge]
  exact homMk_eq_of_toEdgeHomotopyCategory e.hom a ha

/-- An isomorphism of vertices in the homotopy category is realized by the coherent interval. -/
theorem exists_coherentIso_of_isomorphic_vertices {Q : SSet.{u}} [Q.Quasicategory]
    {x y : Q _⦋0⦌} (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    ∃ (h : coherentIso.{u} ⟶ Q),
      h.app (op ⦋0⦌) coherentIso.x₀ = x ∧ h.app (op ⦋0⦌) coherentIso.x₁ = y := by
  obtain ⟨h, h₀, h₁, _⟩ := exists_coherentIso_representing_iso e
  exact ⟨h, h₀, h₁⟩

/-- If the restriction of a map along a monomorphism is isomorphic to a
prescribed diagram, the diagram extends along that same monomorphism. -/
theorem exists_extension_of_functionSpaceIsoClass_eq {K L X : SSet.{u}} [X.Quasicategory]
    (i : K ⟶ L) [Mono i] (r : L ⟶ X) (d : K ⟶ X)
    (h : functionSpaceIsoClass (i ≫ r) = functionSpaceIsoClass d) :
    ∃ g : L ⟶ X, i ≫ g = d := by
  obtain ⟨e⟩ := Quotient.exact h
  obtain ⟨b, hb₀, hb₁⟩ := exists_coherentIso_of_isomorphic_vertices e
  let p := (pre i).app X
  let a : (Δ[0] : SSet.{u}) ⟶ (ihom L).obj X :=
    yonedaEquiv.symm (functionSpaceVertexEquiv L X r)
  have sq : CommSq a coherentIso.sourceInclusion p b := ⟨by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, show yonedaEquiv a = _ from Equiv.apply_symm_apply _ _,
      show p = (pre i).app X from rfl, functionSpaceVertexEquiv_pre,
      yonedaEquiv_comp, coherentIso.sourceInclusion_eq_const, yonedaEquiv_const, hb₀]⟩
  let po := Functor.PullbackObjObj.ofIsTerminal internalHom i (terminal.from X) terminalIsTerminal
  have : (⊤_ SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
  have hp : quasicategoryIsofibrations p :=
    quasicategoryIsofibrations_leibnizCotensor
      (quasicategoryIsofibrations_terminal_from X) po
  have hl := ((quasicategoryIsofibrations_iff p).1 hp).2.sq_hasLift sq
  let g := (functionSpaceVertexEquiv L X).symm (sq.lift.app (op ⦋0⦌) coherentIso.x₁)
  refine ⟨g, (functionSpaceVertexEquiv K X).injective ?_⟩
  rw [← functionSpaceVertexEquiv_pre, Equiv.apply_symm_apply]
  exact congrArg (fun f => f.app (op ⦋0⦌) coherentIso.x₁) sq.fac_right |>.trans hb₁

/-- The base inclusion of a simplicial right cone is a monomorphism. -/
theorem mono_rightConeInclusion (K : SSet.{u}) :
    Mono (simplicialJoinInl K (Δ[0] : SSet.{u})) := by
  let i := initial.to (Δ[0] : SSet.{u})
  let : IsIso (simplicialJoinInl K (⊥_ SSet.{u})) := isIso_simplicialJoinInl_initial K
  let : Mono (simplicialJoinBifunctor.map (𝟙 K ×ₘ i)) := simplicialJoin_map_mono (𝟙 K) i
  have h := simplicialJoinInl_naturality (𝟙 K) i
  rw [Category.id_comp] at h
  rw [← h]
  infer_instance

/-- A categorical equivalence of quasicategories preserves and reflects
`κ`-filteredness (HTT Remark 5.3.1.11). -/
theorem isKappaFiltered_iff_of_categoricalEquivalence {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}} {f : C ⟶ D}
    (hf : categoricalEquivalences f) : IsKappaFiltered C κ ↔ IsKappaFiltered D κ := by
  let T := hoFunctor ⋙ isomorphismClasses
  have hpost := (categoricalEquivalences_iff_postcomposition f).1 hf
  constructor
  · intro hC
    refine ⟨inferInstance, hC.isRegular, ?_⟩
    intro K hK d
    let i := simplicialJoinInl K (Δ[0] : SSet.{u})
    let : Mono i := mono_rightConeInclusion K
    obtain ⟨z, hz⟩ := (hpost K).surjective (functionSpaceIsoClass d)
    obtain ⟨c, rfl⟩ := functionSpaceIsoClass_surjective K C z
    obtain ⟨r, hr⟩ := hC.extend hK c
    apply exists_extension_of_functionSpaceIsoClass_eq i (r ≫ f) d
    rw [← Category.assoc, show i ≫ r = c from hr]
    exact (post_functionSpaceIsoClass c f).symm.trans hz
  · intro hD
    refine ⟨inferInstance, hD.isRegular, ?_⟩
    intro K hK c
    let L := simplicialJoin K (Δ[0] : SSet.{u})
    let i := simplicialJoinInl K (Δ[0] : SSet.{u})
    let : Mono i := mono_rightConeInclusion K
    obtain ⟨t, ht⟩ := hD.extend hK (c ≫ f)
    obtain ⟨z, hz⟩ := (hpost L).surjective (functionSpaceIsoClass t)
    obtain ⟨r, rfl⟩ := functionSpaceIsoClass_surjective L C z
    have hr := (post_functionSpaceIsoClass r f).symm.trans hz
    have hi := congrArg (T.map ((pre i).app D)) hr
    rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass, show i ≫ t = c ≫ f from ht] at hi
    apply exists_extension_of_functionSpaceIsoClass_eq i r c
    apply (hpost K).injective
    simpa only [post_functionSpaceIsoClass, Category.assoc] using hi

end LeanFormalizations.Quasicategories
