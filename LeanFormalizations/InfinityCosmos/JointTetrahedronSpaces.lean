module

public import LeanFormalizations.InfinityCosmos.PrescribedTriangleSpaces
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import all LeanFormalizations.Quasicategories.SimplicialCategoryGeneratingLifts
import LeanFormalizations.Quasicategories.CategoricalAnodynePushouts
import LeanFormalizations.Quasicategories.PrefixPointJoinHornIntersection
import LeanFormalizations.Quasicategories.SubcomplexRangePushout
import LeanFormalizations.Quasicategories.SimplicialLocalFibration
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# Two tetrahedra with a common free face

The fixed horns specify three faces on either side. Their 013 faces have
a common boundary. The space of joint extensions is the pullback over
the space of triangles with this boundary.

The pushout calculation follows the Shared proof of
`lastHornBoundary_isPushout`, here at the inner horn Λ[3,2].
The [horn API](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean#L341-L427)
is by Joël Riou and Nick Ward (Mathlib, Apache-2.0).
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe v

namespace LeanFormalizations.Quasicategories.JointTetrahedron

open PrescribedTriangle

noncomputable section

private theorem intersection :
    (horn.{v} 3 2).preimage (stdSimplex.δ 2) = boundary 2 := by
  rw [horn_eq_iSup, Subcomplex.preimage_iSup, boundary_eq_iSup]
  apply le_antisymm
  · apply iSup_le
    rintro ⟨i, hi⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
    rw [preimage_face_delta]
    exact le_iSup (fun i : Fin 3 ↦ stdSimplex.face.{v} {i}ᶜ) j
  · apply iSup_le
    intro j
    refine le_iSup_of_le (f := fun j : {i : Fin 4 // i ≠ 2} ↦
      (stdSimplex.face.{v} {j.val}ᶜ).preimage (stdSimplex.δ 2))
      ⟨(2 : Fin 4).succAbove j, Fin.succAbove_ne _ _⟩
      (preimage_face_delta 2 j).symm.le

theorem overlap :
    horn.{v} 3 2 ⊓ Subcomplex.range (stdSimplex.δ 2) =
      Subcomplex.range ((boundary 2).ι ≫ stdSimplex.δ 2) := by
  rw [← image_preimage_eq_inf_range, intersection, Subcomplex.image_eq_range]

/-- The three sides of face 013 are already in the horn. -/
@[expose] def rimInHorn : (∂Δ[2] : SSet.{v}) ⟶ Λ[3, 2] :=
  Subcomplex.lift ((boundary 2).ι ≫ stdSimplex.δ 2) (overlap ▸ inf_le_left)

@[reassoc] theorem rimInHorn_ι :
    rimInHorn.{v} ≫ (horn 3 2).ι = (boundary 2).ι ≫ stdSimplex.δ 2 :=
  Subcomplex.lift_ι _ _

private theorem cover :
    horn.{v} 3 2 ⊔ stdSimplex.face {(2 : Fin 4)}ᶜ = boundary 3 := by
  rw [horn_eq_iSup, boundary_eq_iSup]
  apply le_antisymm
  · let F (i : Fin 4) := stdSimplex.face.{v} {i}ᶜ
    exact sup_le (iSup_le fun j ↦ le_iSup F j.val) (le_iSup F 2)
  · apply iSup_le
    intro i
    by_cases hi : i = 2
    · subst i
      exact le_sup_right
    · exact le_sup_of_le_left
        (le_iSup (fun k : {i : Fin 4 // i ≠ 2} ↦ stdSimplex.face.{v} {k.val}ᶜ) ⟨i, hi⟩)

private def inclusion : (Λ[3, 2] : SSet.{v}) ⟶ ∂Δ[3] :=
  Subcomplex.homOfLE (cover ▸ le_sup_left)

private theorem glue :
    IsPushout rimInHorn.{v} (boundary 2).ι inclusion (boundary.ι 2) := by
  have : Mono (rimInHorn.{v} ≫ (horn 3 2).ι) := by rw [rimInHorn_ι]; infer_instance
  have hi : Subcomplex.range (horn.{v} 3 2).ι = horn 3 2 := Subfunctor.range_ι _
  apply Subcomplex.isPushout_of_range_sup_inf (CommSq.mk rimInHorn_ι)
  · rw [hi, show Subcomplex.range _ = _ from stdSimplex.range_δ _]
    exact cover
  · rw [hi, rimInHorn_ι]
    exact overlap

variable {Q R : SSet.{v}} {b : (∂Δ[2] : SSet) ⟶ Q}

/-- Three prescribed faces of a tetrahedron, leaving the specified rim on 013. -/
structure Side (b : (∂Δ[2] : SSet) ⟶ Q) where
  diagram : (Λ[3, 2] : SSet) ⟶ Q
  fixed : rimInHorn ≫ diagram = b

local instance : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint

/-- The space in which the free faces must agree. -/
abbrev middle (b : (∂Δ[2] : SSet) ⟶ Q) := prescribedExtensions (boundary 2).ι (point _ _ b)

/-- The whole tetrahedron with faces 123, 023 and 012 fixed. -/
abbrev extensions (s : Side b) := prescribedExtensions (horn 3 2).ι (point _ _ s.diagram)

variable (s t : Side b)

abbrev full := pullback.fst (extensionCoreRestriction (horn 3 2).ι Q) (point _ _ s.diagram)
abbrev triangle (b : (∂Δ[2] : SSet) ⟶ Q) :=
  pullback.fst (extensionCoreRestriction (boundary 2).ι Q) (point _ _ b)

open MonoidalClosed in
theorem restrict_comp {A B C : SSet.{v}} (i : A ⟶ B) (j : B ⟶ C) :
    extensionCoreRestriction j Q ≫ extensionCoreRestriction i Q =
      extensionCoreRestriction (i ≫ j) Q := by
  change equivalenceCoreFunctor.map _ ≫ equivalenceCoreFunctor.map _ =
    equivalenceCoreFunctor.map _
  rw [← Functor.map_comp]
  apply congrArg equivalenceCoreFunctor.map
  change (pre j ≫ pre i).app Q = (pre (i ≫ j)).app Q
  rw [pre_map]

namespace Relative

variable {T : SSet.{v}} {b₀ : T ⟶ extensionCore ∂Δ[2] Q}

/-- A family of prescribed horns over a possibly varying rim. -/
structure Horn (b₀ : T ⟶ extensionCore ∂Δ[2] Q) where
  hornMap : T ⟶ extensionCore Λ[3, 2] Q
  onRim : hornMap ≫ extensionCoreRestriction rimInHorn Q = b₀

variable (s : Horn b₀)

abbrev wholeMap := pullback.fst (extensionCoreRestriction (horn 3 2).ι Q) s.hornMap
abbrev baseFace (b₀ : T ⟶ extensionCore ∂Δ[2] Q) :=
  pullback.fst (extensionCoreRestriction (boundary 2).ι Q) b₀

/-- Take face 013 while retaining the parameter itself. -/
@[expose] def faceMap :
    prescribedExtensions (horn 3 2).ι s.hornMap ⟶ prescribedExtensions (boundary 2).ι b₀ :=
  pullback.lift (wholeMap s ≫ extensionCoreRestriction (stdSimplex.δ 2) Q)
    (pullback.snd (extensionCoreRestriction (horn 3 2).ι Q) s.hornMap) (by
      rw [Category.assoc, restrict_comp, ← rimInHorn_ι, ← restrict_comp, ← Category.assoc,
        wholeMap, pullback.condition, Category.assoc, s.onRim])

@[reassoc] theorem faceMap_baseFace :
    faceMap s ≫ baseFace b₀ = wholeMap s ≫ extensionCoreRestriction (stdSimplex.δ 2) Q :=
  pullback.lift_fst _ _ _

/-- The pushout of the horn and its missing face along the rim is the
full boundary, also when both prescriptions vary. -/
theorem fibration_faceMap [Q.Quasicategory] : Fibration (faceMap s) := by
  have sq : IsPullback (extensionCoreRestriction (boundary.ι 2) Q)
      (extensionCoreRestriction inclusion Q) (extensionCoreRestriction (boundary 2).ι Q)
      (extensionCoreRestriction rimInHorn Q) :=
    (isPullback_equivalenceCoreMap_of_quasicategoryIsofibrations
      (isPullback_pre_of_isPushout glue Q)
      (quasicategoryIsofibrations_pre_of_mono (boundary 2).ι Q)).flip
  let r := extensionCoreRestriction (boundary 2).ι Q
  let h := extensionCoreRestriction (horn 3 2).ι Q
  let p := s.hornMap
  let k := extensionCoreRestriction (boundary 3).ι Q
  let l := extensionCoreRestriction inclusion Q
  let d := extensionCoreRestriction (boundary.ι (2 : Fin 4)) Q
  have out : IsPullback (baseFace b₀) (pullback.snd r b₀) r
      (p ≫ extensionCoreRestriction rimInHorn Q) := by
    rw [show p ≫ extensionCoreRestriction rimInHorn Q = b₀ from s.onRim]
    exact IsPullback.of_hasPullback _ _
  have bot := IsPullback.of_right' out sq
  have hl : k ≫ l = h := by unfold k l; rw [restrict_comp]; rfl
  have hd : k ≫ d = extensionCoreRestriction (stdSimplex.δ 2) Q := by
    unfold k d; rw [restrict_comp]; rfl
  have whole : IsPullback (wholeMap s) (faceMap s ≫ pullback.snd r b₀) (k ≫ l) p := by
    rw [hl, show faceMap s ≫ pullback.snd r b₀ = pullback.snd h p from
      pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  have top := whole.of_bot (v₁₂ := k) (v₂₂ := l) (v₁₁ := faceMap s) (by
    apply sq.hom_ext
    · rw [Category.assoc, Category.assoc, sq.lift_fst, faceMap_baseFace]
      exact congrArg (wholeMap s ≫ ·) hd
    · rw [Category.assoc, Category.assoc, sq.lift_snd, hl]
      erw [← Category.assoc, pullback.lift_snd, ← pullback.condition]) bot
  exact (modelCategoryQuillen.fibration_iff _).2 (modelCategoryQuillen.J.rlp.of_isPullback top
    ((modelCategoryQuillen.fibration_iff k).1 (fibration_extensionCoreRestriction _ _)))

end Relative

abbrev constantHorn : Relative.Horn (point _ _ b) :=
  ⟨point _ _ s.diagram, by rw [point_pre, s.fixed]⟩

/-- Restrict to face 013, retaining the fixed boundary. -/
@[expose] def missing : extensions s ⟶ middle b :=
  Relative.faceMap (constantHorn s)

@[reassoc] theorem missing_triangle :
    missing s ≫ triangle b = full s ≫ extensionCoreRestriction (stdSimplex.δ 2) Q :=
  Relative.faceMap_baseFace (constantHorn s)

/-- A specific extension computes the actual vertex on the common rim. -/
theorem missing_vertex (u : Δ[3] ⟶ Q) (h : (horn 3 2).ι ≫ u = s.diagram) :
    ∃ x : (extensions s) _⦋0⦌,
      yonedaEquiv.symm ((missing s).app _ x) ≫ triangle b =
        point _ _ (stdSimplex.δ 2 ≫ u) := by
  let a : Δ[0] ⟶ extensions s := pullback.lift (point _ _ u) (𝟙 _)
    (show _ ≫ extensionCoreRestriction (horn 3 2).ι Q = _ ≫ point _ _ s.diagram by
      rw [point_pre, h, Category.id_comp])
  have ha : a ≫ full s = point _ _ u := pullback.lift_fst _ _ _
  refine ⟨yonedaEquiv a, ?_⟩
  rw [← yonedaEquiv_comp, Equiv.symm_apply_apply, Category.assoc, missing_triangle,
    ← Category.assoc, ha, point_pre]

section Kan
variable [Q.Quasicategory]

/-- Varying the free face lifts through actual tetrahedra, keeping the horn fixed. -/
theorem fibration_missing : Fibration (missing s) :=
  Relative.fibration_faceMap (constantHorn s)

abbrev projection :=
  pullback.snd (extensionCoreRestriction (horn 3 2).ι Q) (point _ _ s.diagram)

/-- One horn alone has a contractible space of extensions, including its free face. -/
theorem trivial_projection : (monomorphisms SSet.{v}).rlp (projection s) := by
  have he := (innerAnodyneExtensions.horn_ι (n := 3) (i := 2)
    (by decide) (by decide)).categoricalEquivalence
  exact (monomorphisms SSet.{v}).rlp.of_isPullback (IsPullback.of_hasPullback _ _)
    (rlp_monomorphisms_equivalenceCoreMap_of_categoricalEquivalences
      (quasicategoryIsofibrations_pre_of_mono (horn 3 2).ι Q)
      ((categoricalEquivalences_iff_pre _).1 he Q))

theorem nonempty_extensions : Nonempty ((extensions s) _⦋0⦌) := by
  obtain ⟨g, _⟩ := hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (trivial_projection s)
  exact ⟨yonedaEquiv g⟩

/-- No choice of one-sided extension can change the component of its free face. -/
theorem component_unique (x y : (extensions s) _⦋0⦌) :
    π₀.mk ((missing s).app _ x) = π₀.mk ((missing s).app _ y) := by
  have h : π₀.mk x = π₀.mk y := by
    apply (SimplicialCategoryGenerators.bijective_mapπ₀
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (trivial_projection s))).1
    rw [mapπ₀_mk, mapπ₀_mk]
    exact congrArg π₀.mk (stdSimplex.obj₀Equiv.injective (Fin.eq_zero _ |>.trans (Fin.eq_zero _).symm))
  exact congrArg (mapπ₀ (missing s)) h

/-- Both tetrahedra have the very same 013 face, in every parameter degree. -/
abbrev joint := pullback (missing s) (missing t)

theorem kan_extensions : (extensions s).KanComplex := by
  let := fibration_extensionCoreRestriction (horn 3 2).ι Q
  let := kanFibration_pullback_snd (extensionCoreRestriction (horn 3 2).ι Q)
    (point _ _ s.diagram)
  exact isFibrant_of_fibration (projection s)

theorem kan_middle (b : (∂Δ[2] : SSet) ⟶ Q) : (middle b).KanComplex := by
  let := fibration_extensionCoreRestriction (boundary 2).ι Q
  let := kanFibration_pullback_snd (extensionCoreRestriction (boundary 2).ι Q) (point _ _ b)
  exact isFibrant_of_fibration
    (pullback.snd (extensionCoreRestriction (boundary 2).ι Q) (point _ _ b))

theorem kan_joint : (joint s t).KanComplex := by
  let := kan_extensions t
  let := fibration_missing s
  let := kanFibration_pullback_snd (missing s) (missing t)
  exact isFibrant_of_fibration (pullback.snd (missing s) (missing t))

/-- The exact obstruction to filling both horns at once. The test uses any
two individual extensions. The conclusion requires a literally common face. -/
theorem joint_iff (x : (extensions s) _⦋0⦌) (y : (extensions t) _⦋0⦌) :
    Nonempty ((joint s t) _⦋0⦌) ↔
      π₀.mk ((missing s).app _ x) = π₀.mk ((missing t).app _ y) := by
  constructor
  · rintro ⟨z⟩
    let a := pullback.fst (missing s) (missing t)
    let d := pullback.snd (missing s) (missing t)
    rw [component_unique s x (a.app _ z), component_unique t y (d.app _ z)]
    exact congrArg π₀.mk (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := missing s) (g := missing t)) _) z)
  · intro h
    let := fibration_missing s
    obtain ⟨x', _, hx⟩ := SimplicialLocalFibration.exists_vertex_over_of_mapπ₀_eq
      (missing s) (π₀.mk x) ((missing t).app _ y) h
    refine ⟨yonedaEquiv (pullback.lift (yonedaEquiv.symm x') (yonedaEquiv.symm y)
      (f := missing s) (g := missing t) ?_)⟩
    apply yonedaEquiv.injective
    simpa only [yonedaEquiv_comp, Equiv.apply_symm_apply] using hx

end Kan

section Comparison

variable (m : Q ⟶ R)

/-- Postcompose the entire prescribed horn, including its rim. -/
@[expose] def Side.post : Side (b ≫ m) where
  diagram := s.diagram ≫ m
  fixed := by rw [← Category.assoc, s.fixed]

def postSide : extensions s ⟶ extensions (s.post m) :=
  changeTarget m (horn 3 2).ι _ _ (point_post s.diagram m)

def postMiddle (b : (∂Δ[2] : SSet) ⟶ Q) : middle b ⟶ middle (b ≫ m) :=
  changeTarget m (boundary 2).ι _ _ (point_post b m)

@[reassoc] theorem postSide_full :
    postSide s m ≫ full (s.post m) = full s ≫ extensionCorePostcomp Δ[3] m :=
  changeTarget_fst m (horn 3 2).ι _ _ (point_post s.diagram m)

@[reassoc] theorem postMiddle_triangle (b : (∂Δ[2] : SSet) ⟶ Q) :
    postMiddle m b ≫ triangle (b ≫ m) = triangle b ≫ extensionCorePostcomp Δ[2] m :=
  changeTarget_fst m (boundary 2).ι _ _ (point_post b m)

theorem postSide_missing :
    postSide s m ≫ missing (s.post m) = missing s ≫ postMiddle m b := by
  apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  change _ ≫ triangle (b ≫ m) = _ ≫ triangle (b ≫ m)
  rw [Category.assoc, Category.assoc, missing_triangle, postSide_full_assoc,
    postMiddle_triangle, missing_triangle_assoc, extensionCoreRestriction_naturality]

/-- The comparison uses the same postcomposition on both tetrahedra. -/
def jointMap : joint s t ⟶ joint (s.post m) (t.post m) :=
  pullback.map _ _ _ _ (postSide s m) (postSide t m) (postMiddle m b)
    (postSide_missing s m).symm (postSide_missing t m).symm

abbrev first := pullback.fst (missing s) (missing t)
abbrev second := pullback.snd (missing s) (missing t)

theorem jointMap_first :
    jointMap s t m ≫ first (s.post m) (t.post m) ≫ full (s.post m) =
      first s t ≫ full s ≫ extensionCorePostcomp Δ[3] m := by
  simp only [jointMap, first, pullback.map, pullback.lift_fst_assoc, Category.assoc, postSide_full]

theorem jointMap_second :
    jointMap s t m ≫ second (s.post m) (t.post m) ≫ full (t.post m) =
      second s t ≫ full t ≫ extensionCorePostcomp Δ[3] m := by
  simp only [jointMap, second, pullback.map, pullback.lift_snd_assoc, Category.assoc, postSide_full]

theorem hasSimplicialHomotopyInverse_jointMap [Q.Quasicategory] [R.Quasicategory]
    (hm : categoricalEquivalences m) :
    HasSimplicialHomotopyInverse (jointMap s t m) := by
  let := kan_extensions s
  let := kan_extensions t
  let := kan_extensions (s.post m)
  let := kan_extensions (t.post m)
  let := kan_middle b
  let := kan_middle (b ≫ m)
  let := fibration_missing s
  let := fibration_missing (s.post m)
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (postSide t m) (postSide s m) (postMiddle m b)
    (postSide_missing t m) (postSide_missing s m)
    (changeTarget_inverse m (horn 3 2).ι _ _ (point_post t.diagram m) hm)
    (changeTarget_inverse m (horn 3 2).ι _ _ (point_post s.diagram m) hm)
    (changeTarget_inverse m (boundary 2).ι _ _ (point_post b m) hm)

end Comparison

/-- The strict conditions on a pair of families, for every simplicial parameter. -/
theorem lift_iff {Z : SSet.{v}} (u v : Z ⟶ extensionCore Δ[3] Q) :
    (∃ w : Z ⟶ joint s t, w ≫ first s t ≫ full s = u ∧ w ≫ second s t ≫ full t = v) ↔
      u ≫ extensionCoreRestriction (horn 3 2).ι Q =
        stdSimplex.isTerminalObj₀.from Z ≫ point _ _ s.diagram ∧
      v ≫ extensionCoreRestriction (horn 3 2).ι Q =
        stdSimplex.isTerminalObj₀.from Z ≫ point _ _ t.diagram ∧
      u ≫ extensionCoreRestriction (stdSimplex.δ (2 : Fin 4)) Q =
        v ≫ extensionCoreRestriction (stdSimplex.δ (2 : Fin 4)) Q := by
  constructor
  · rintro ⟨w, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [Category.assoc, Category.assoc, full, pullback.condition, ← Category.assoc,
        ← Category.assoc]
      exact congrArg (· ≫ point _ _ s.diagram) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [Category.assoc, Category.assoc, full, pullback.condition, ← Category.assoc,
        ← Category.assoc]
      exact congrArg (· ≫ point _ _ t.diagram) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, ← missing_triangle,
        ← missing_triangle, first, second, pullback.condition_assoc]
  · rintro ⟨hu, hv, h⟩
    let x : Z ⟶ extensions s := pullback.lift u _ hu
    let y : Z ⟶ extensions t := pullback.lift v _ hv
    have hx : x ≫ full s = u := pullback.lift_fst _ _ _
    have hy : y ≫ full t = v := pullback.lift_fst _ _ _
    have e : x ≫ missing s = y ≫ missing t := by
      apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      change _ ≫ triangle b = _ ≫ triangle b
      rw [Category.assoc, Category.assoc, missing_triangle, missing_triangle,
        ← Category.assoc, ← Category.assoc, hx, hy, h]
    exact ⟨pullback.lift x y e, by rw [first, pullback.lift_fst_assoc, hx],
      by rw [second, pullback.lift_snd_assoc, hy]⟩

/-- Existence on vertices amounts to a pair of honest tetrahedra sharing face 013. -/
theorem joint_iff_diagrams :
    Nonempty ((joint s t) _⦋0⦌) ↔
      ∃ u v : Δ[3] ⟶ Q, (horn 3 2).ι ≫ u = s.diagram ∧
        (horn 3 2).ι ≫ v = t.diagram ∧ stdSimplex.δ 2 ≫ u = stdSimplex.δ 2 ≫ v := by
  have test (u v : Δ[3] ⟶ Q) := lift_iff s t (point _ _ u) (point _ _ v)
  simp only [point_pre, stdSimplex.isTerminalObj₀.hom_ext
    (stdSimplex.isTerminalObj₀.from Δ[0]) (𝟙 _), Category.id_comp, EmbeddingLike.apply_eq_iff_eq] at test
  constructor
  · rintro ⟨x⟩
    let w := yonedaEquiv.symm x
    obtain ⟨u, hu⟩ := (point _ _).surjective (w ≫ first s t ≫ full s)
    obtain ⟨v, hv⟩ := (point _ _).surjective (w ≫ second s t ≫ full t)
    exact ⟨u, v, (test u v).mp ⟨w, hu.symm, hv.symm⟩⟩
  · rintro ⟨u, v, h⟩
    obtain ⟨w, _⟩ := (test u v).mpr h
    exact ⟨yonedaEquiv w⟩

end

end LeanFormalizations.Quasicategories.JointTetrahedron
