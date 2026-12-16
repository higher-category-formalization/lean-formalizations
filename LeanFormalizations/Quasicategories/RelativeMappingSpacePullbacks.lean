module

public import LeanFormalizations.Quasicategories.OvercategoryRelativeFiber
public import LeanFormalizations.Quasicategories.RightMappingSpaces
public import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion

/-!
# Right mapping spaces as pullbacks of relative overcategories

Restricting the relative overcategory projection along the source vertex
recovers the induced right mapping-space map. This is the strict pullback
used in [HTT Lemma 2.4.4.1](https://people.math.harvard.edu/~lurie/papers/HTT.pdf#page=148).
For an inner fibration, every vertex fiber of the relative projection can
therefore be tested on an actual right mapping-space map. If all of those
maps lift against monomorphisms, the relative projection does as well.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories

universe u

noncomputable section

private abbrev vertex {X : SSet.{u}} (x : X _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ X :=
  SSet.const x

private abbrev sliceProjection {X : SSet.{u}} (x : X _⦋0⦌) : leftJoinExtensions (vertex x) ⟶ X :=
  leftJoinExtensionsProjection (vertex x)

private abbrev mappingProjection {X : SSet.{u}} (x y : X _⦋0⦌) :
    rightMappingSpace x y ⟶ leftJoinExtensions (vertex y) := pullback.fst _ _

private theorem sliceProjection_change {K X : SSet.{u}} {s t : K ⟶ X} (h : s = t) :
    eqToHom (congrArg leftJoinExtensions h) ≫ leftJoinExtensionsProjection t =
      leftJoinExtensionsProjection s := by
  subst t
  simp

private theorem joinEquiv_change {K T X : SSet.{u}} {s t : K ⟶ X} (h : s = t)
    (a : (simplicialJoinUnderRight K).obj T ⟶ Under.mk s)
    (b : (simplicialJoinUnderRight K).obj T ⟶ Under.mk t) (hab : a.right = b.right) :
    (simplicialJoinUnderRightAdjunction K).homEquiv T (Under.mk s) a ≫
        eqToHom (congrArg leftJoinExtensions h) =
      (simplicialJoinUnderRightAdjunction K).homEquiv T (Under.mk t) b := by
  subst t
  obtain rfl : a = b := Under.UnderMorphism.ext hab
  exact Category.comp_id _

private abbrev joinEquiv {T X : SSet.{u}} (y : X _⦋0⦌) :
    ((simplicialJoinUnderRight (Δ[0] : SSet.{u})).obj T ⟶ Under.mk (vertex y)) ≃
      (T ⟶ leftJoinExtensions (vertex y)) :=
  (simplicialJoinUnderRightAdjunction _).homEquiv _ _

private theorem rightMappingSpaceHomEquiv_val {T X : SSet.{u}} (x y : X _⦋0⦌)
    (m : T ⟶ rightMappingSpace x y) :
    (rightMappingSpaceHomEquiv T x y m).val =
      ((joinEquiv y).symm (m ≫ mappingProjection x y)).right := rfl

private theorem mappingProjection_postcomp {X Y : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌) :
    mappingProjection x y ≫ leftJoinExtensionsPostcomp (vertex y) f ≫
        eqToHom (congrArg leftJoinExtensions (SSet.const_comp (X := Δ[0]) y f)) =
      rightMappingSpaceMap f x y ≫ mappingProjection (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) := by
  let K := (Δ[0] : SSet.{u})
  let T := rightMappingSpace x y
  let x' := f.app (op ⦋0⦌) x
  let y' := f.app (op ⦋0⦌) y
  let e := joinEquiv (T := T) y
  let e' := joinEquiv (T := T) y'
  let a := e.symm (mappingProjection x y)
  let b := e'.symm (rightMappingSpaceMap f x y ≫ mappingProjection x' y')
  have ha : e a = mappingProjection x y := e.apply_symm_apply _
  have hb : e' b = rightMappingSpaceMap f x y ≫ mappingProjection x' y' := e'.apply_symm_apply _
  have hab : a.right ≫ f = b.right := by
    have h := rightMappingSpaceMap_homEquiv f x y (𝟙 T)
    rw [Category.id_comp, rightMappingSpaceHomEquiv_val, rightMappingSpaceHomEquiv_val,
      Category.id_comp] at h
    exact h.symm
  let h := SSet.const_comp (X := K) y f
  let a' := a ≫ Under.homMk (V := Under.mk (vertex y ≫ f)) f rfl
  let d := (simplicialJoinUnderRightAdjunction K).homEquiv T (Under.mk (vertex y ≫ f)) a'
  let k := eqToHom (congrArg leftJoinExtensions h)
  have hd : e a ≫ leftJoinExtensionsPostcomp (vertex y) f = d :=
    leftJoinExtensionsPostcomp_homEquiv (vertex y) f a
  calc
    mappingProjection x y ≫ leftJoinExtensionsPostcomp (vertex y) f ≫ k =
        e a ≫ leftJoinExtensionsPostcomp (vertex y) f ≫ k :=
      congrArg (· ≫ leftJoinExtensionsPostcomp (vertex y) f ≫ k) ha.symm
    _ = d ≫ k := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ k) hd)
    _ = e' b := joinEquiv_change h a' b hab
    _ = rightMappingSpaceMap f x y ≫ mappingProjection x' y' := hb

/-- Under the actual base change of the relative overcategory along the
vertex `x`, the induced map is the existing right mapping-space map. -/
theorem isPullback_rightMappingSpaceMap_relativeOvercategory {X Y : SSet.{u}}
    (f : X ⟶ Y) (x y : X _⦋0⦌) :
    ∃ j : rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) ⟶
        pullback f (leftJoinExtensionsProjection ((SSet.const y : Δ[0] ⟶ X) ≫ f)),
      j ≫ pullback.fst _ _ = SSet.const x ∧
      j ≫ pullback.snd _ _ =
        pullback.fst _ _ ≫
          eqToHom (congrArg leftJoinExtensions (SSet.const_comp (X := Δ[0]) y f).symm) ∧
      IsPullback (pullback.fst _ _) (rightMappingSpaceMap f x y)
        (leftJoinExtensionsRelativeProjection (SSet.const y : Δ[0] ⟶ X) f) j := by
  let x' := f.app (op ⦋0⦌) x
  let y' := f.app (op ⦋0⦌) y
  let r := leftJoinExtensionsProjection (vertex y ≫ f)
  let c := eqToIso (congrArg leftJoinExtensions (SSet.const_comp (X := Δ[0]) y f))
  let s := mappingProjection x' y'
  let t : rightMappingSpace x' y' ⟶ (Δ[0] : SSet.{u}) := pullback.snd _ _
  let q := rightMappingSpaceMap f x y
  let p := leftJoinExtensionsRelativeProjection (vertex y) f
  have hc : c.inv ≫ r = sliceProjection y' :=
    sliceProjection_change (SSet.const_comp (X := Δ[0]) y f).symm
  have ht : s ≫ sliceProjection y' = t ≫ vertex x' := pullback.condition
  let j : rightMappingSpace x' y' ⟶ pullback f r :=
    pullback.lift (t ≫ vertex x) (s ≫ c.inv) (by
      rw [Category.assoc, SSet.const_comp, Category.assoc, hc, ht])
  have j₁ : j ≫ pullback.fst f r = t ≫ vertex x := pullback.lift_fst _ _ _
  have j₂ : j ≫ pullback.snd f r = s ≫ c.inv := pullback.lift_snd _ _ _
  have hchange : IsPullback c.inv (sliceProjection y') r (𝟙 Y) :=
    IsPullback.of_horiz_isIso ⟨hc.trans (Category.comp_id _).symm⟩
  have hout : IsPullback (j ≫ pullback.snd f r) t r (vertex x ≫ f) := by
    rw [j₂]
    have h : IsPullback (s ≫ c.inv) t r (vertex x' ≫ 𝟙 Y) :=
      (IsPullback.of_hasPullback (sliceProjection y') (vertex x')).paste_horiz hchange
    rw [Category.comp_id] at h
    exact (SSet.const_comp (X := Δ[0]) x f).symm ▸ h
  have hbot : IsPullback j t (pullback.fst f r) (vertex x) :=
    hout.of_right j₁ (IsPullback.of_hasPullback f r).flip
  have houter : IsPullback (mappingProjection x y) (q ≫ t) (p ≫ pullback.fst f r) (vertex x) := by
    rw [leftJoinExtensionsRelativeProjection_fst]
    rw [stdSimplex.isTerminalObj₀.hom_ext (q ≫ t) (pullback.snd (sliceProjection y) (vertex x))]
    exact IsPullback.of_hasPullback (sliceProjection y) (vertex x)
  have hcomm : mappingProjection x y ≫ p = q ≫ j := by
    apply pullback.hom_ext
    · rw [Category.assoc, leftJoinExtensionsRelativeProjection_fst, Category.assoc, j₁,
        SSet.comp_const]
      exact (pullback.condition (f := sliceProjection y) (g := vertex x)).trans
        (SSet.comp_const _ x)
    · rw [Category.assoc, leftJoinExtensionsRelativeProjection_snd, Category.assoc, j₂]
      apply (cancel_mono c.hom).1
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact mappingProjection_postcomp f x y
  exact ⟨j, j₁.trans (SSet.comp_const t x), j₂, houter.of_bot hcomm hbot⟩

/-- Triviality of all right mapping-space maps implies triviality of the
relative overcategory projection, for an inner fibration. -/
theorem rlp_monomorphisms_leftJoinExtensionsRelativeProjection_of_rightMappingSpaceMap
    {X Y : SSet.{u}} (f : X ⟶ Y) [InnerFibration f]
    (hMap : ∀ x y, (monomorphisms SSet.{u}).rlp (rightMappingSpaceMap f x y))
    (y : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp
      (leftJoinExtensionsRelativeProjection (SSet.const y : Δ[0] ⟶ X) f) := by
  let r := leftJoinExtensionsProjection (vertex y ≫ f)
  let p := leftJoinExtensionsRelativeProjection (vertex y) f
  let y' := f.app (op ⦋0⦌) y
  let c := eqToIso (congrArg leftJoinExtensions (SSet.const_comp (X := Δ[0]) y f))
  apply rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers p
    (rightFibrations_leftJoinExtensionsRelativeProjection (vertex y) f)
  intro v
  let x := SSet.yonedaEquiv (v ≫ pullback.fst f r)
  let x' := f.app (op ⦋0⦌) x
  have hx : v ≫ pullback.fst f r = vertex x :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero x)
  obtain ⟨j, j₁, j₂, hj⟩ := isPullback_rightMappingSpaceMap_relativeOvercategory f x y
  let b := v ≫ pullback.snd f r ≫ c.hom
  have hc : c.hom ≫ sliceProjection y' = r :=
    sliceProjection_change (SSet.const_comp (X := Δ[0]) y f)
  have hb : b ≫ sliceProjection y' = 𝟙 _ ≫ vertex x' := by
    change (v ≫ pullback.snd f r ≫ c.hom) ≫ sliceProjection y' = _
    rw [Category.assoc, Category.assoc, hc,
      ← pullback.condition, ← Category.assoc, hx, SSet.const_comp,
      Category.id_comp]
  let w : (Δ[0] : SSet.{u}) ⟶ rightMappingSpace x' y' := pullback.lift b (𝟙 _) hb
  have hw₁ : w ≫ mappingProjection x' y' = b := pullback.lift_fst _ _ _
  have hw : w ≫ j = v := by
    apply pullback.hom_ext
    · rw [Category.assoc, j₁, SSet.comp_const, hx]
    · rw [Category.assoc, j₂]
      change w ≫ mappingProjection x' y' ≫ c.inv = v ≫ pullback.snd f r
      rw [← Category.assoc, hw₁]
      change (v ≫ pullback.snd f r ≫ c.hom) ≫ c.inv = _
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let q := rightMappingSpaceMap f x y
  have hFiber := (IsPullback.of_hasPullback q w).paste_horiz hj
  rw [hw] at hFiber
  let e := hFiber.isoPullback
  let e₀ := SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso (terminalIsTerminal (C := SSet.{u}))
  let R := (monomorphisms SSet.{u}).rlp
  have hq : R (pullback.snd q w) := R.pullback_snd q w (hMap x y)
  have hTerm : R (e.inv ≫ pullback.snd q w ≫ e₀.hom) :=
    R.comp_mem _ _ (rlp_of_isIso _ _) (R.comp_mem _ _ hq (rlp_of_isIso _ _))
  have he : e.inv ≫ pullback.snd q w ≫ e₀.hom = terminal.from (pullback p v) :=
    terminalIsTerminal.hom_ext _ _
  exact he ▸ hTerm

end

end LeanFormalizations.Quasicategories
