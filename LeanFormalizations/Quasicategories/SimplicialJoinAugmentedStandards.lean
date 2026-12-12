module

public import LeanFormalizations.Quasicategories.SimplicialJoinMonoidal
public import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality

/-!
# Joins of standard simplices including the empty ordinal

HTT Definition 1.2.8.1 (IAS April 9, 2017, printed p. 40) includes
zero values of both indices in the natural comparison for joins of
standard simplices. Extend the standard-simplex functor by the empty
simplicial set. The ordinary comparison and the empty unitors then
assemble into a single natural isomorphism on pairs of augmented
ordinals. Naturality includes the maps from an empty to a nonempty
block, detected by the inclusion of the other block.
-/

public section

open CategoryTheory Limits MonoidalCategory
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

/-- Standard simplices indexed by all finite ordinals, with the initial
simplicial set at the empty ordinal. -/
@[expose] def stdSimplexWithEmpty : AugmentedSimplexCategory ⥤ SSet.{u} :=
  WithInitial.lift SSet.stdSimplex.{u} (fun p ↦ initial.to (SSet.stdSimplex.{u}.obj p))
    (fun _ _ _ ↦ initialIsInitial.hom_ext _ _)

/-- The join of the simplices of two augmented ordinals is the simplex
of their ordered sum. At an empty block we use the corresponding unitor. -/
@[expose] def simplicialJoinAugmentedStdIso (A B : AugmentedSimplexCategory) :
    simplicialJoin (stdSimplexWithEmpty.{u}.obj A) (stdSimplexWithEmpty.obj B) ≅
      stdSimplexWithEmpty.obj (A ⊗ B) :=
  match A, B with
  | .of p, .of q => simplicialJoinStdIso p.len q.len
  | .star, .of q => simplicialJoinLeftUnitor (SSet.stdSimplex.{u}.obj q)
  | .of p, .star => simplicialJoinRightUnitor (SSet.stdSimplex.{u}.obj p)
  | .star, .star => simplicialJoinLeftUnitor (⊥_ SSet.{u})

/-- With two empty inputs the component, defined using the left unitor,
also agrees with the right unitor. -/
theorem simplicialJoinAugmentedStdIso_empty_empty :
    simplicialJoinAugmentedStdIso.{u} .star .star =
      simplicialJoinRightUnitor (⊥_ SSet.{u}) := by
  have h : (simplicialJoinAugmentedStdIso.{u} .star .star).symm =
      (simplicialJoinRightUnitor (⊥_ SSet.{u})).symm :=
    Iso.ext (initialIsInitial.hom_ext _ _)
  exact congrArg Iso.symm h

private theorem inl_of_star (p : SimplexCategory) :
    AugmentedSimplexCategory.inl (.of p) .star = 𝟙 (WithInitial.of p) := by
  change 𝟙 (WithInitial.of p) ≫ 𝟙 _ = _
  rw [Category.id_comp]

private theorem inr_star_of (q : SimplexCategory) :
    AugmentedSimplexCategory.inr .star (.of q) = 𝟙 (WithInitial.of q) := by
  change 𝟙 (WithInitial.of q) ≫ 𝟙 _ = _
  rw [Category.id_comp]

/-- The comparison agrees with the first block of the ordered sum,
including the unique arrow out of the empty ordinal. -/
theorem simplicialJoinAugmentedStdIso_inl (A B : AugmentedSimplexCategory) :
    simplicialJoinInl (stdSimplexWithEmpty.{u}.obj A) (stdSimplexWithEmpty.obj B) ≫
        (simplicialJoinAugmentedStdIso A B).hom =
      stdSimplexWithEmpty.{u}.map (AugmentedSimplexCategory.inl A B) := by
  cases A with
  | star => exact initialIsInitial.hom_ext _ _
  | of p =>
    cases B with
    | of q => exact simplicialJoinStdIso_inl p.len q.len
    | star =>
      rw [inl_of_star]
      exact (simplicialJoinRightUnitor (SSet.stdSimplex.{u}.obj p)).inv_hom_id.trans
        (stdSimplexWithEmpty.{u}.map_id (.of p)).symm

/-- The comparison agrees with the second block of the ordered sum,
including the unique arrow out of the empty ordinal. -/
theorem simplicialJoinAugmentedStdIso_inr (A B : AugmentedSimplexCategory) :
    simplicialJoinInr (stdSimplexWithEmpty.{u}.obj A) (stdSimplexWithEmpty.obj B) ≫
        (simplicialJoinAugmentedStdIso A B).hom =
      stdSimplexWithEmpty.{u}.map (AugmentedSimplexCategory.inr A B) := by
  cases B with
  | star => exact initialIsInitial.hom_ext _ _
  | of q =>
    cases A with
    | of p => exact simplicialJoinStdIso_inr p.len q.len
    | star =>
      rw [inr_star_of]
      exact (simplicialJoinLeftUnitor (SSet.stdSimplex.{u}.obj q)).inv_hom_id.trans
        (stdSimplexWithEmpty.{u}.map_id (.of q)).symm

/-- Naturality for all pairs of augmented simplex operators, including the
maps that insert a nonempty block in place of an empty one. -/
theorem simplicialJoinAugmentedStdIso_naturality {A A' B B' : AugmentedSimplexCategory}
    (f : A ⟶ A') (g : B ⟶ B') :
    simplicialJoinBifunctor.map (stdSimplexWithEmpty.{u}.map f ×ₘ stdSimplexWithEmpty.map g) ≫
        (simplicialJoinAugmentedStdIso A' B').hom =
      (simplicialJoinAugmentedStdIso A B).hom ≫ stdSimplexWithEmpty.map (f ⊗ₘ g) := by
  cases A with
  | star =>
    have : IsIso (simplicialJoinInr (stdSimplexWithEmpty.{u}.obj .star)
        (stdSimplexWithEmpty.obj B)) := isIso_simplicialJoinInr_initial _
    apply (cancel_epi (simplicialJoinInr (stdSimplexWithEmpty.{u}.obj .star)
      (stdSimplexWithEmpty.obj B))).1
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
      simplicialJoinAugmentedStdIso_inr, ← Category.assoc (simplicialJoinInr _ _),
      simplicialJoinAugmentedStdIso_inr, ← CategoryTheory.Functor.map_comp,
      ← CategoryTheory.Functor.map_comp, AugmentedSimplexCategory.inr_comp_tensorHom]
  | of p =>
    cases B with
    | star =>
      have : IsIso (simplicialJoinInl (stdSimplexWithEmpty.{u}.obj (.of p))
          (stdSimplexWithEmpty.obj .star)) := isIso_simplicialJoinInl_initial _
      apply (cancel_epi (simplicialJoinInl (stdSimplexWithEmpty.{u}.obj (.of p))
        (stdSimplexWithEmpty.obj .star))).1
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
        simplicialJoinAugmentedStdIso_inl, ← Category.assoc (simplicialJoinInl _ _),
        simplicialJoinAugmentedStdIso_inl, ← CategoryTheory.Functor.map_comp,
        ← CategoryTheory.Functor.map_comp, AugmentedSimplexCategory.inl_comp_tensorHom]
    | of q =>
      cases A' with
      | star => exact (WithInitial.false_of_to_star f).elim
      | of p' =>
        cases B' with
        | star => exact (WithInitial.false_of_to_star g).elim
        | of q' =>
          exact simplicialJoinStdIso_naturality (WithInitial.down f) (WithInitial.down g)

/-- Inserting a nonempty left block acts on the surviving simplex by
the given operator followed by the right block inclusion. -/
theorem simplicialJoinStdIso_naturality_empty_left (p : ℕ) {q q' : ℕ}
    (g : ⦋q⦌ ⟶ ⦋q'⦌) :
    simplicialJoinBifunctor.map (initial.to (Δ[p] : SSet.{u}) ×ₘ SSet.stdSimplex.map g) ≫
        (simplicialJoinStdIso p q').hom =
      (simplicialJoinLeftUnitor Δ[q]).hom ≫
        SSet.stdSimplex.map (g ≫ AugmentedSimplexCategory.inr' ⦋p⦌ ⦋q'⦌) := by
  let i := WithInitial.starInitial.to (WithInitial.of ⦋p⦌)
  let j : WithInitial.of ⦋q⦌ ⟶ WithInitial.of ⦋q'⦌ := g
  have h := AugmentedSimplexCategory.inr_comp_tensorHom i j
  rw [inr_star_of] at h
  have hn := simplicialJoinAugmentedStdIso_naturality.{u} i j
  rw [(Category.id_comp (i ⊗ₘ j)).symm.trans h] at hn
  exact hn

/-- Inserting a nonempty right block acts on the surviving simplex by
the given operator followed by the left block inclusion. -/
theorem simplicialJoinStdIso_naturality_empty_right {p p' : ℕ} (f : ⦋p⦌ ⟶ ⦋p'⦌)
    (q : ℕ) :
    simplicialJoinBifunctor.map (SSet.stdSimplex.map f ×ₘ initial.to (Δ[q] : SSet.{u})) ≫
        (simplicialJoinStdIso p' q).hom =
      (simplicialJoinRightUnitor Δ[p]).hom ≫
        SSet.stdSimplex.map (f ≫ AugmentedSimplexCategory.inl' ⦋p'⦌ ⦋q⦌) := by
  let i : WithInitial.of ⦋p⦌ ⟶ WithInitial.of ⦋p'⦌ := f
  let j := WithInitial.starInitial.to (WithInitial.of ⦋q⦌)
  have h := AugmentedSimplexCategory.inl_comp_tensorHom i j
  rw [inl_of_star] at h
  have hn := simplicialJoinAugmentedStdIso_naturality.{u} i j
  rw [(Category.id_comp (i ⊗ₘ j)).symm.trans h] at hn
  exact hn

/-- The standard join comparison of HTT Definition 1.2.8.1 as an isomorphism
of bifunctors, with both indices allowed to be zero. -/
@[expose] def simplicialJoinAugmentedStdNatIso :
    stdSimplexWithEmpty.{u}.prod stdSimplexWithEmpty ⋙ simplicialJoinBifunctor ≅
      tensor AugmentedSimplexCategory ⋙ stdSimplexWithEmpty :=
  NatIso.ofComponents (fun p ↦ simplicialJoinAugmentedStdIso p.1 p.2)
    (fun f ↦ simplicialJoinAugmentedStdIso_naturality f.1 f.2)

end

end LeanFormalizations.Quasicategories
