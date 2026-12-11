module

public import LeanFormalizations.Quasicategories.RightMappingSpaces
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-!
# Pullbacks of right mapping simplicial sets

A map to a right mapping simplicial set is represented by a map from a
join whose two endpoint restrictions are fixed. In a pullback of simplicial
sets, the pullback universal property glues these representatives and
their endpoint equations. This supplies the strict mapping-space comparison
used with the fibrancy result of HTT Lemma 2.4.4.1 in base-change questions
such as HTT Corollary 2.4.4.5.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The induced right mapping-space map with a specified pair of image vertices. -/
noncomputable def rightMappingSpaceMapTo {X Y : SSet.{u}} (f : X ⟶ Y)
    (x y : X _⦋0⦌) {x' y' : Y _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y') :
    rightMappingSpace x y ⟶ rightMappingSpace x' y' :=
  rightMappingSpaceMap f x y ≫ eqToHom (congrArg₂ rightMappingSpace hx hy)

/-- Under the join correspondence, endpoint transport leaves the
postcomposition formula unchanged. -/
theorem rightMappingSpaceMapTo_homEquiv {X Y T : SSet.{u}} (f : X ⟶ Y)
    (x y : X _⦋0⦌) {x' y' : Y _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = x') (hy : f.app (op ⦋0⦌) y = y')
    (g : T ⟶ rightMappingSpace x y) :
    (rightMappingSpaceHomEquiv T x' y' (g ≫ rightMappingSpaceMapTo f x y hx hy)).val =
      (rightMappingSpaceHomEquiv T x y g).val ≫ f := by
  subst x' y'
  simpa [rightMappingSpaceMapTo] using rightMappingSpaceMap_homEquiv f x y g

/-- An actual pullback of simplicial sets induces a pullback of right mapping
simplicial sets. Commutativity of the ambient square identifies the two images
of each endpoint in the base. -/
theorem isPullback_rightMappingSpaceMap {P X Y Z : SSet.{u}}
    {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (x y : P _⦋0⦌) :
    IsPullback (rightMappingSpaceMap a x y) (rightMappingSpaceMap b x y)
      (rightMappingSpaceMap f (a.app (op ⦋0⦌) x) (a.app (op ⦋0⦌) y))
      (rightMappingSpaceMapTo g (b.app (op ⦋0⦌) x) (b.app (op ⦋0⦌) y)
        (congrArg (fun k : P ⟶ Z ↦ k.app (op ⦋0⦌) x) h.w.symm)
        (congrArg (fun k : P ⟶ Z ↦ k.app (op ⦋0⦌) y) h.w.symm)) := by
  let xX := a.app (op ⦋0⦌) x
  let yX := a.app (op ⦋0⦌) y
  let xY := b.app (op ⦋0⦌) x
  let yY := b.app (op ⦋0⦌) y
  let xZ := f.app (op ⦋0⦌) xX
  let yZ := f.app (op ⦋0⦌) yX
  let hx : g.app (op ⦋0⦌) xY = xZ := congrArg (fun k : P ⟶ Z ↦ k.app _ x) h.w.symm
  let hy : g.app (op ⦋0⦌) yY = yZ := congrArg (fun k : P ⟶ Z ↦ k.app _ y) h.w.symm
  let a' := rightMappingSpaceMap a x y
  let b' := rightMappingSpaceMap b x y
  let f' := rightMappingSpaceMap f xX yX
  let g' := rightMappingSpaceMapTo g xY yY hx hy
  change IsPullback a' b' f' g'
  have condition : a' ≫ f' = b' ≫ g' := by
    apply (rightMappingSpaceHomEquiv _ xZ yZ).injective
    apply Subtype.ext
    change (rightMappingSpaceHomEquiv _ xZ yZ (_ ≫ rightMappingSpaceMap f xX yX)).val =
      (rightMappingSpaceHomEquiv _ xZ yZ (_ ≫ rightMappingSpaceMapTo g xY yY hx hy)).val
    rw [rightMappingSpaceMap_homEquiv, rightMappingSpaceMapTo_homEquiv]
    have ha := rightMappingSpaceMap_homEquiv a x y (𝟙 (rightMappingSpace x y))
    have hb := rightMappingSpaceMap_homEquiv b x y (𝟙 (rightMappingSpace x y))
    rw [Category.id_comp] at ha hb
    rw [ha, hb, Category.assoc, Category.assoc, h.w]
  apply IsPullback.of_isLimit' ⟨condition⟩
  refine PullbackCone.isLimitAux' _ (fun s ↦ ?_)
  let eX := rightMappingSpaceHomEquiv s.pt xX yX
  let eY := rightMappingSpaceHomEquiv s.pt xY yY
  let eP := rightMappingSpaceHomEquiv s.pt x y
  let lX := eX s.fst
  let lY := eY s.snd
  have agree : lX.val ≫ f = lY.val ≫ g := by
    have hs := congrArg (fun k ↦ (rightMappingSpaceHomEquiv s.pt xZ yZ k).val) s.condition
    change (rightMappingSpaceHomEquiv s.pt xZ yZ
      (s.fst ≫ rightMappingSpaceMap f xX yX)).val =
      (rightMappingSpaceHomEquiv s.pt xZ yZ
        (s.snd ≫ rightMappingSpaceMapTo g xY yY hx hy)).val at hs
    rw [rightMappingSpaceMap_homEquiv, rightMappingSpaceMapTo_homEquiv] at hs
    exact hs
  let l := h.lift lX.val lY.val agree
  have source : simplicialJoinInl s.pt Δ[0] ≫ l = SSet.const x := by
    apply h.hom_ext
    · simpa [l, SSet.const_comp] using lX.property.1
    · simpa [l, SSet.const_comp] using lY.property.1
  have target : simplicialJoinInr s.pt Δ[0] ≫ l = SSet.const y := by
    apply h.hom_ext
    · simpa [l, SSet.const_comp] using lX.property.2
    · simpa [l, SSet.const_comp] using lY.property.2
  let lift := eP.symm ⟨l, source, target⟩
  have liftValue : (eP lift).val = l := by simp [lift]
  have liftFst : lift ≫ a' = s.fst := by
    apply eX.injective
    apply Subtype.ext
    change (eX (lift ≫ rightMappingSpaceMap a x y)).val = lX.val
    rw [rightMappingSpaceMap_homEquiv, liftValue, h.lift_fst]
  have liftSnd : lift ≫ b' = s.snd := by
    apply eY.injective
    apply Subtype.ext
    change (eY (lift ≫ rightMappingSpaceMap b x y)).val = lY.val
    rw [rightMappingSpaceMap_homEquiv, liftValue, h.lift_snd]
  refine ⟨lift, liftFst, liftSnd, fun {m} hmX hmY ↦ ?_⟩
  apply eP.injective
  apply Subtype.ext
  apply h.hom_ext
  · rw [← rightMappingSpaceMap_homEquiv a x y m, ← rightMappingSpaceMap_homEquiv a x y lift]
    exact congrArg (fun k ↦ (eX k).val) (hmX.trans liftFst.symm)
  · rw [← rightMappingSpaceMap_homEquiv b x y m, ← rightMappingSpaceMap_homEquiv b x y lift]
    exact congrArg (fun k ↦ (eY k).val) (hmY.trans liftSnd.symm)

end LeanFormalizations.Quasicategories
