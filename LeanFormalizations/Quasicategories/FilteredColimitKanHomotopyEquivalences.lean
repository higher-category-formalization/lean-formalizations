module

public import LeanFormalizations.Quasicategories.KanHomotopyCategory
public import Mathlib.CategoryTheory.Limits.Filtered
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import LeanFormalizations.Quasicategories.FilteredColimitMonoLifting
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks

/-!
# Filtered colimits of homotopy equivalences of Kan complexes

The natural mapping path factorization expresses each pointwise equivalence
as a section of one trivial Kan fibration followed by another. Passing both
fibrations and the section to the actual colimit proves the claim without
choosing compatible homotopy inverses at the stages.

This is an input to the homotopy pullback calculation in the proof of
[HTT Proposition 5.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=413)
(April 9, 2017, printed p. 395).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet KanHomotopyCategory
open CartesianMonoidalCategory (fst snd lift whiskerLeft_snd)

noncomputable section

/-- A filtered colimit of Kan complexes is a Kan complex. -/
theorem kanComplex_colimit_of_filtered {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ SSet.{u}) (hF : ∀ j, (F.obj j).KanComplex) : (colimit F).KanComplex := by
  let : IsConnected J := IsFiltered.isConnected J
  let p : F ⟶ (Functor.const J).obj (⊤_ SSet.{u}) :=
    { app := fun _ ↦ terminal.from _
      naturality := fun _ _ _ ↦ terminal.hom_ext _ _ }
  have h : Fibration (terminal.from (colimit F)) :=
    fibration_of_isColimit_of_filtered p (colimit.isColimit F) (isColimitConstCocone J _)
      (terminal.from _) (fun _ ↦ terminal.hom_ext _ _) fun j ↦ by
        let := hF j
        exact inferInstanceAs (Fibration (terminal.from (F.obj j)))
  exact (isFibrant_iff _).2 h

private def evaluatePath {J : Type u} [SmallCategory J]
    (F : J ⥤ SSet.{u}) (i : Fin 2) : F ⋙ ihom (Δ[1] : SSet.{u}) ⟶ F where
  app j := arrowEndpoint (F.obj j) i
  naturality _ _ f := arrowEndpoint_postcomp i (F.map f)

private def constantPaths {J : Type u} [SmallCategory J]
    (F : J ⥤ SSet.{u}) : F ⟶ F ⋙ ihom (Δ[1] : SSet.{u}) where
  app j := curry (snd (Δ[1] : SSet.{u}) (F.obj j))
  naturality i j f := by
    change F.map f ≫ curry (snd Δ[1] (F.obj j)) =
      curry (snd Δ[1] (F.obj i)) ≫ (ihom Δ[1]).map (F.map f)
    rw [← curry_natural_left, ← curry_natural_right, whiskerLeft_snd]

@[simp]
private theorem constantPaths_evaluatePath {J : Type u} [SmallCategory J]
    (F : J ⥤ SSet.{u}) (i : Fin 2) : constantPaths F ≫ evaluatePath F i = 𝟙 F := by
  apply NatTrans.ext
  funext j
  change curry (snd Δ[1] (F.obj j)) ≫ arrowEndpoint (F.obj j) i = 𝟙 _
  rw [curry_arrowEndpoint]
  simp [leftCylinderEndpoint]

/-- In the mapping path pullback, the map to the target given by the free
endpoint is a Kan fibration. -/
private theorem fibration_pathProjection {X Y P : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    {f : X ⟶ Y} {a : P ⟶ (ihom (Δ[1] : SSet.{u})).obj Y} {r : P ⟶ X}
    (hP : IsPullback a r (arrowEndpoint Y 0) f) :
    Fibration (a ≫ arrowEndpoint Y 1) := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro A B j hj
  let : HasLiftingProperty j (terminal.from X) :=
    (SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance j hj
  let : HasLiftingProperty j (arrowEndpoints Y) :=
    (SSet.modelCategoryQuillen.fibration_iff _).1 (fibration_arrowEndpoints Y) j hj
  constructor
  intro top bottom sq
  let sqX : CommSq (top ≫ r) j (terminal.from X) (terminal.from B) :=
    ⟨terminal.hom_ext _ _⟩
  let x := sqX.lift
  have hx : j ≫ x = top ≫ r := sqX.fac_left
  let square : CommSq (top ≫ a) j (arrowEndpoints Y) (lift (x ≫ f) bottom) := ⟨by
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_fst,
        reassoc_of% hx] using congrArg (top ≫ ·) hP.w
    · simpa only [Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_snd] using sq.w⟩
  let y := square.lift
  have hy₀ : y ≫ arrowEndpoint Y 0 = x ≫ f := by
    simpa only [y, Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_fst]
      using congrArg (· ≫ fst Y Y) square.fac_right
  have hy₁ : y ≫ arrowEndpoint Y 1 = bottom := by
    simpa only [y, Category.assoc, arrowEndpoints, CartesianMonoidalCategory.lift_snd]
      using congrArg (· ≫ snd Y Y) square.fac_right
  refine CommSq.HasLift.mk' ⟨hP.lift y x hy₀, ?_, ?_⟩
  · apply hP.hom_ext
    · simpa only [Category.assoc, hP.lift_fst] using square.fac_left
    · simpa only [Category.assoc, hP.lift_snd] using sqX.fac_left
  · rw [← Category.assoc, hP.lift_fst, hy₁]

private theorem homotopyInverse_section_comp_iff
    {X Y P : SSet.{u}} [X.KanComplex] [Y.KanComplex] [P.KanComplex]
    {s : X ⟶ P} {r : P ⟶ X} (hs : s ≫ r = 𝟙 X)
    (hr : HasSimplicialHomotopyInverse r) (q : P ⟶ Y) :
    HasSimplicialHomotopyInverse (s ≫ q) ↔ HasSimplicialHomotopyInverse q := by
  let X' : KanHomotopyCategory.{u} := ⟨X, inferInstance⟩
  let Y' : KanHomotopyCategory.{u} := ⟨Y, inferInstance⟩
  let P' : KanHomotopyCategory.{u} := ⟨P, inferInstance⟩
  let : IsIso (classOf (X := P') (Y := X') r) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hr
  let : IsIso (classOf (X := X') (Y := P') s ≫ classOf (Y := X') r) := by
    rw [← classOf_comp, hs, classOf_id]
    infer_instance
  let : IsIso (classOf (X := X') (Y := P') s) :=
    IsIso.of_isIso_comp_right _ (classOf (X := P') (Y := X') r)
  rw [← isIso_classOf_iff_hasSimplicialHomotopyInverse (X := X') (Y := Y'),
    ← isIso_classOf_iff_hasSimplicialHomotopyInverse (X := P') (Y := Y'),
    classOf_comp (X := X') (Y := P') (Z := Y') s q]
  exact isIso_comp_left_iff (classOf (X := X') (Y := P') s) _

/-- The actual colimit map of a pointwise homotopy equivalence between
filtered diagrams of Kan complexes is a simplicial homotopy equivalence. -/
theorem hasSimplicialHomotopyInverse_colimMap_of_filtered {J : Type u} [SmallCategory J]
    [IsFiltered J] {F G : J ⥤ SSet.{u}} (p : F ⟶ G)
    (hF : ∀ j, (F.obj j).KanComplex) (hG : ∀ j, (G.obj j).KanComplex)
    (hp : ∀ j, HasSimplicialHomotopyInverse (p.app j)) :
    HasSimplicialHomotopyInverse (colimMap p) := by
  let W := pullback (evaluatePath G 0) p
  let a : W ⟶ G ⋙ ihom Δ[1] := pullback.fst (evaluatePath G 0) p
  let r : W ⟶ F := pullback.snd (evaluatePath G 0) p
  let q : W ⟶ G := a ≫ evaluatePath G 1
  let s : F ⟶ W := pullback.lift (p ≫ constantPaths G) (𝟙 F) (by simp)
  have hs : s ≫ r = 𝟙 F := pullback.lift_snd _ _ _
  have hsq : s ≫ q = p := by
    change s ≫ a ≫ evaluatePath G 1 = p
    rw [← Category.assoc, show s ≫ a = p ≫ constantPaths G from pullback.lift_fst _ _ _,
      Category.assoc, constantPaths_evaluatePath, Category.comp_id]
  have stage (j : J) : IsPullback (a.app j) (r.app j) (arrowEndpoint (G.obj j) 0) (p.app j) :=
    (IsPullback.of_hasPullback (evaluatePath G 0) p).map ((evaluation J SSet.{u}).obj j)
  have hr (j : J) : (monomorphisms SSet.{u}).rlp (r.app j) := by
    let := hG j
    exact (monomorphisms _).rlp.of_isPullback (stage j) (rlp_monomorphisms_sourceEndpoint _)
  have hW (j : J) : (W.obj j).KanComplex := by
    let := hF j
    let : Fibration (r.app j) := (SSet.modelCategoryQuillen.fibration_iff _).2
      fun _ _ i hi ↦ hr j i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi)
    exact isFibrant_of_fibration (r.app j)
  have hq (j : J) : (monomorphisms SSet.{u}).rlp (q.app j) := by
    let := hF j
    let := hG j
    let := hW j
    let : Fibration (q.app j) := fibration_pathProjection (stage j)
    have hs' : s.app j ≫ r.app j = 𝟙 _ := NatTrans.congr_app hs j
    have hsq' : s.app j ≫ q.app j = p.app j := NatTrans.congr_app hsq j
    have hcomp : HasSimplicialHomotopyInverse (s.app j ≫ q.app j) := hsq'.symm ▸ hp j
    obtain ⟨t, ⟨H⟩, ⟨K⟩⟩ := (homotopyInverse_section_comp_iff hs'
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (hr j)) (q.app j)).1 hcomp
    exact rlp_monomorphisms_of_fibration_of_homotopyInverse _ t H K
  let := kanComplex_colimit_of_filtered F hF
  let := kanComplex_colimit_of_filtered G hG
  let := kanComplex_colimit_of_filtered W hW
  have hs' : colimMap s ≫ colimMap r = 𝟙 _ := by
    change colim.map s ≫ colim.map r = 𝟙 (colim.obj F)
    rw [← colim.map_comp, hs, colim.map_id]
  have hsq' : colimMap s ≫ colimMap q = colimMap p := by
    change colim.map s ≫ colim.map q = colim.map p
    rw [← colim.map_comp, hsq]
  rw [← hsq']
  exact (homotopyInverse_section_comp_iff hs'
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (rlp_monomorphisms_colimitMap_of_filtered r hr)) _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (rlp_monomorphisms_colimitMap_of_filtered q hq))

end

end LeanFormalizations.Quasicategories
