module

public import LeanFormalizations.Quasicategories.WalkingFamilyLocalization

/-!
# The image test on ordinary component categories

For the geometric model intended in [HTT A.3.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=911),
weak equivalences induce equivalences on component categories. Given this
identification for the target replacement, compute the functor induced by a
localized map using a cofibrant source and a fibrant target. The answer tests
the marked arrows *in the original component categories*.
-/

public section
open CategoryTheory Limits EnrichedCategory HomotopicalAlgebra MorphismProperty

universe u w
namespace LeanFormalizations.Quasicategories.WalkingFamilyLocalization

open RightMappingComparison SimplicialComponents SimplicialCategoryGenerators WalkingInversion
open LeanFormalizations InversionPushout BatchInversion
attribute [local instance] enrichedFunctorCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The forward generator as an actual arrow of the walking component category. -/
abbrev forward := homMk (C := ArrowShape.{u}) (x := .source) (y := .target) PUnit.unit

/-- Read a representative `a` between replacements as a functor between the
original component categories, by transporting at the two ends. -/
abbrev roofFunctor {C C' D Y : SCat.{u}} (q : C' ⟶ C) (a : C' ⟶ Y) (r : D ⟶ Y)
    [(componentFunctor q).IsEquivalence] [(componentFunctor r).IsEquivalence] :=
  (componentFunctor q).inv ⋙ componentFunctor a ⋙ (componentFunctor r).inv

private theorem mark_roof_iff {C C' D Y : SCat.{u}} (q : C' ⟶ C) (a : C' ⟶ Y) (r : D ⟶ Y)
    [(componentFunctor q).IsEquivalence] [(componentFunctor r).IsEquivalence] (m : ArrowShape ⟶ C') :
    Mark (m ≫ a) ↔ IsIso ((roofFunctor q a r).map ((componentFunctor (m ≫ q)).map forward)) := by
  let e := (componentFunctor m).map forward
  let F := componentFunctor q
  let G := componentFunctor a
  let K := componentFunctor r
  have step := NatIso.isIso_map_iff (Functor.isoWhiskerRight F.asEquivalence.unitIso G) e
  change IsIso (G.map e) ↔ IsIso (K.inv.map (G.map (F.inv.map (F.map e))))
  exact step.trans (isIso_iff_of_reflects_iso _ K.inv).symm

variable [ModelCategory SCat.{u}]
  [(weakEquivalences SCat.{u}).IsStableUnderCobaseChangeAgainst (cofibrations SCat.{u})]
  (gen : Generates.{u}) (invTest : CofTest invert.{u} Mark)
  {I : Type w} [HasCoproductsOfShape I SCat.{u}] {C D : SCat.{u}} (ψ : I → (ArrowShape ⟶ C))
  {H : Type*} [Category* H] (Q : SCat.{u} ⥤ H) [Q.IsLocalization (weakEquivalences SCat.{u})]

include gen invTest in
/-- Given a representative of a localized arrow between replacements, test its
ordinary functor on the original marked component arrows. No lifts of these
marks are extra hypotheses: the source replacement is a trivial fibration. -/
theorem image_of_roof {C' Y : SCat.{u}} (q : C' ⟶ C) [Fibration q] [WeakEquivalence q]
    [(componentFunctor q).IsEquivalence] (r : D ⟶ Y) [WeakEquivalence r] [IsFibrant Y]
    [(componentFunctor r).IsEquivalence] (h : Q.obj C ⟶ Q.obj D) (a : C' ⟶ Y)
    (fac : Q.map a = Q.map q ≫ h ≫ Q.map r) :
    (∃ b, Q.map (inclusion ψ) ≫ b = h) ↔
      ∀ i, IsIso ((roofFunctor q a r).map ((componentFunctor (ψ i)).map forward)) := by
  let _ := arrow_cofibrant gen
  have liftMark (i : I) : ∃ m : ArrowShape ⟶ C', m ≫ q = ψ i := by
    let s : CommSq (initial.to C') (initial.to ArrowShape) q (ψ i) := ⟨initial.hom_ext _ _⟩
    exact ⟨s.lift,s.fac_right⟩
  choose m hm using liftMark
  have rep (i : I) : Q.map (m i ≫ a) = Q.map (ψ i) ≫ h ≫ Q.map r := by
    rw [Q.map_comp, fac, ← Q.map_comp_assoc, hm]
  rw [image_of_representatives gen invTest ψ Q r h _ rep]
  exact forall_congr' fun i ↦ (hm i ▸ mark_roof_iff q a r (m i))

include gen invTest in
/-- For every localized map, produce an actual representative between the model
resolutions and the induced functor used in the image condition. Only the
component equivalence of the target resolution must be supplied in addition
to the model and inversion inputs. -/
theorem exists_roof_image (h : Q.obj C ⟶ Q.obj D)
    [(componentFunctor (FibrantObject.HoCat.iResolutionObj D)).IsEquivalence] :
    let q := CofibrantObject.HoCat.pResolutionObj C
    let r := FibrantObject.HoCat.iResolutionObj D
    letI := componentFunctor_isEquivalence_of_rlp q (gen.symm ▸ mem_trivialFibrations q)
    ∃ a : CofibrantObject.HoCat.resolutionObj C ⟶ FibrantObject.HoCat.resolutionObj D,
      Q.map a = Q.map q ≫ h ≫ Q.map r ∧ ((∃ b, Q.map (inclusion ψ) ≫ b = h) ↔
        ∀ i, IsIso ((roofFunctor q a r).map ((componentFunctor (ψ i)).map forward))) := by
  dsimp only
  obtain ⟨a,ha⟩ := map_surjective_of_isLocalization Q _ _
    (Q.map (CofibrantObject.HoCat.pResolutionObj C) ≫ h ≫ Q.map (FibrantObject.HoCat.iResolutionObj D))
  let _ := componentFunctor_isEquivalence_of_rlp (CofibrantObject.HoCat.pResolutionObj C)
    (gen.symm ▸ mem_trivialFibrations _)
  exact ⟨a,ha,image_of_roof gen invTest ψ Q _ _ h a ha⟩

end
end LeanFormalizations.Quasicategories.WalkingFamilyLocalization
