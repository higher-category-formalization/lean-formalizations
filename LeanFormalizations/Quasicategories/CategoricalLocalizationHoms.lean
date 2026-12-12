module

public import LeanFormalizations.Quasicategories.CategoricalInverses
public import Mathlib.CategoryTheory.Localization.Predicate
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import Mathlib.CategoryTheory.Localization.HomEquiv

/-!
# Maps into quasicategories in the categorical localization

For any ordinary localization of simplicial sets at categorical equivalences,
maps into a quasicategory are classified by isomorphism classes of vertices
of its function space. This gives the Hom calculation in the
[proof of HTT Proposition 1.2.7.3](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L1451-L1467)
for the categorical-equivalence predicate defined by restriction tests.
-/

public section

open CategoryTheory MonoidalClosed Opposite
open CartesianMonoidalCategory (fst lift lift_fst)
open LeanFormalizations.Quasicategories

universe u v w

namespace SSet

variable {D : Type w} [Category.{v} D]

/-- To identify two representatives of a function-space class it suffices
to invert the coherent cylinder projection at their common source. -/
theorem map_eq_of_functionSpaceIsoClass_eq_of_isIso_cylinder (F : SSet.{u} ⥤ D)
    {X Q : SSet.{u}} [Q.Quasicategory] {f g : X ⟶ Q}
    (hc : IsIso (F.map (fst X coherentIso.{u})))
    (h : functionSpaceIsoClass f = functionSpaceIsoClass g) : F.map f = F.map g := by
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
  have e : F.map (lift (𝟙 X) (SSet.const coherentIso.x₀)) =
      F.map (lift (𝟙 X) (SSet.const coherentIso.x₁)) := by
    rw [← cancel_mono (F.map (fst X coherentIso.{u})), ← F.map_comp, ← F.map_comp,
      lift_fst, lift_fst]
  rw [← h₀, ← h₁, F.map_comp, F.map_comp, e]

/-- Any functor inverting categorical equivalences identifies representatives
of the same function-space class into a quasicategory. -/
theorem map_eq_of_functionSpaceIsoClass_eq (F : SSet.{u} ⥤ D)
    (hF : categoricalEquivalences.IsInvertedBy F)
    {X Q : SSet.{u}} [Q.Quasicategory] {f g : X ⟶ Q}
    (h : functionSpaceIsoClass f = functionSpaceIsoClass g) : F.map f = F.map g :=
  map_eq_of_functionSpaceIsoClass_eq_of_isIso_cylinder F
    (hF _ (categoricalEquivalence_of_rlp_monomorphisms (coherentIso.rlp_cylinder_fst X))) h

private noncomputable abbrev oppositeTest (Q : SSet.{u}) : SSet.{u} ⥤ (Type u)ᵒᵖ :=
  (MonoidalClosed.internalHom ⋙ (evaluation SSet SSet).obj Q ⋙
    hoFunctor ⋙ isomorphismClasses).rightOp

private theorem inverts_oppositeTest (Q : SSet.{u}) [Q.Quasicategory] :
    categoricalEquivalences.IsInvertedBy (oppositeTest Q) := by
  intro X Y f hf
  exact (isIso_op_iff _).mpr ((CategoryTheory.isIso_iff_bijective _).mpr (hf Q))

variable (L : SSet.{u} ⥤ D) [L.IsLocalization categoricalEquivalences]

/-- Localization at categorical equivalences inverts precisely that class,
including for maps with arbitrary simplicial endpoints. -/
theorem isIso_map_iff_categoricalEquivalences {X Y : SSet.{u}} (f : X ⟶ Y) :
    IsIso (L.map f) ↔ categoricalEquivalences f := by
  refine ⟨?_, fun h ↦ Localization.inverts L categoricalEquivalences f h⟩
  intro hf Q _
  let e := Localization.fac (oppositeTest Q) (inverts_oppositeTest Q) L
  have h : IsIso ((oppositeTest Q).map f) := (NatIso.isIso_map_iff e f).mp (by
    dsimp only [Functor.comp_map]
    infer_instance)
  exact (CategoryTheory.isIso_iff_bijective _).mp ((isIso_unop_iff _).mpr h)

/-- Into a quasicategory two simplicial maps agree after localization exactly
when their vertices in the function space are isomorphic. -/
theorem categoricalLocalization_map_eq_iff {X Q : SSet.{u}} [Q.Quasicategory] (f g : X ⟶ Q) :
    L.map f = L.map g ↔ functionSpaceIsoClass f = functionSpaceIsoClass g := by
  refine ⟨?_, map_eq_of_functionSpaceIsoClass_eq L (Localization.inverts L _)⟩
  intro h
  have he := (AreEqualizedByLocalization.mk categoricalEquivalences f g L h).map_eq_of_isInvertedBy
    (oppositeTest Q) (inverts_oppositeTest Q)
  have hm : (hoFunctor ⋙ isomorphismClasses).map ((pre f).app Q) =
      (hoFunctor ⋙ isomorphismClasses).map ((pre g).app Q) := congrArg Quiver.Hom.unop he
  simpa only [pre_functionSpaceIsoClass, Category.comp_id] using
    congrArg (fun k ↦ k (functionSpaceIsoClass (𝟙 Q))) hm

private theorem formalLocalization_map_surjective (X Q : SSet.{u}) [Q.Quasicategory] :
    Function.Surjective (categoricalEquivalences.Q.map (X := X) (Y := Q)) := by
  let W := categoricalEquivalences.{u}
  let O := (Localization.Construction.objEquiv W).symm
  -- Composing a representative on the left with any zigzag still gives a representative.
  let P : MorphismProperty W.Localization := fun A B h ↦
    ∀ g : O B ⟶ Q, ∃ f : O A ⟶ Q, W.Q.map f = h ≫ W.Q.map g
  have : P.IsStableUnderComposition := by
    constructor
    intro A B C a b ha hb g
    obtain ⟨k, hk⟩ := hb g
    obtain ⟨f, hf⟩ := ha k
    exact ⟨f, hf.trans ((congrArg (fun k ↦ a ≫ k) hk).trans (Category.assoc _ _ _).symm)⟩
  have htop : P = ⊤ := by
    apply Localization.Construction.morphismProperty_eq_top
    · intro A B a g
      exact ⟨a ≫ g, W.Q.map_comp _ _⟩
    · intro A B a ha g
      obtain ⟨z, hz⟩ := (ha Q).surjective (functionSpaceIsoClass g)
      obtain ⟨f, rfl⟩ := functionSpaceIsoClass_surjective B Q z
      rw [pre_functionSpaceIsoClass] at hz
      refine ⟨f, ?_⟩
      have h := map_eq_of_functionSpaceIsoClass_eq W.Q W.Q_inverts hz
      rw [W.Q.map_comp] at h
      change W.Q.map f = (Localization.Construction.wIso a ha).inv ≫ W.Q.map g
      exact (Iso.eq_inv_comp (Localization.Construction.wIso a ha)).mpr h
  intro h
  have hh : P h := by rw [htop]; trivial
  obtain ⟨f, hf⟩ := hh (𝟙 Q)
  exact ⟨f, hf.trans ((congrArg (fun k ↦ h ≫ k) (W.Q.map_id Q)).trans (Category.comp_id h))⟩

/-- Every localized map into a quasicategory is represented by a single simplicial map. -/
theorem categoricalLocalization_map_surjective (X Q : SSet.{u}) [Q.Quasicategory] :
    Function.Surjective (L.map (X := X) (Y := Q)) := by
  intro h
  let e := Localization.homEquiv categoricalEquivalences L categoricalEquivalences.Q (X := X) (Y := Q)
  obtain ⟨f, hf⟩ := formalLocalization_map_surjective X Q (e h)
  exact ⟨f, e.injective ((Localization.homEquiv_map _ _ _ f).trans hf)⟩

/-- The Hom set in the ordinary localization at categorical equivalences is
the set of isomorphism classes of functors when the target is a quasicategory. -/
noncomputable def categoricalLocalizationHomEquiv (X Q : SSet.{u}) [Q.Quasicategory] :
    (L.obj X ⟶ L.obj Q) ≃ (hoFunctor ⋙ isomorphismClasses).obj ((ihom X).obj Q) where
  toFun h := functionSpaceIsoClass (Function.surjInv (categoricalLocalization_map_surjective L X Q) h)
  invFun z := L.map (Function.surjInv (functionSpaceIsoClass_surjective X Q) z)
  left_inv h :=
    ((categoricalLocalization_map_eq_iff L _ _).mpr
      (Function.surjInv_eq (functionSpaceIsoClass_surjective X Q) _)).trans
        (Function.surjInv_eq (categoricalLocalization_map_surjective L X Q) h)
  right_inv z :=
    ((categoricalLocalization_map_eq_iff L _ _).mp
      (Function.surjInv_eq (categoricalLocalization_map_surjective L X Q) _)).trans
        (Function.surjInv_eq (functionSpaceIsoClass_surjective X Q) z)

/-- The comparison carries a simplicial map to its own class. -/
@[simp]
theorem categoricalLocalizationHomEquiv_map {X Q : SSet.{u}} [Q.Quasicategory] (f : X ⟶ Q) :
    categoricalLocalizationHomEquiv L X Q (L.map f) = functionSpaceIsoClass f :=
  (categoricalLocalization_map_eq_iff L _ _).mp
    (Function.surjInv_eq (categoricalLocalization_map_surjective L X Q) (L.map f))

/-- Naturality under restriction of the simplicial source. -/
theorem categoricalLocalizationHomEquiv_pre {X Y Q : SSet.{u}} [Q.Quasicategory]
    (i : X ⟶ Y) (h : L.obj Y ⟶ L.obj Q) :
    categoricalLocalizationHomEquiv L X Q (L.map i ≫ h) =
      (hoFunctor ⋙ isomorphismClasses).map ((pre i).app Q)
        (categoricalLocalizationHomEquiv L Y Q h) := by
  obtain ⟨f, rfl⟩ := categoricalLocalization_map_surjective L Y Q h
  rw [← L.map_comp, categoricalLocalizationHomEquiv_map, categoricalLocalizationHomEquiv_map,
    pre_functionSpaceIsoClass]

/-- Naturality under postcomposition between quasicategories. -/
theorem categoricalLocalizationHomEquiv_post {X Q R : SSet.{u}} [Q.Quasicategory] [R.Quasicategory]
    (h : L.obj X ⟶ L.obj Q) (p : Q ⟶ R) :
    categoricalLocalizationHomEquiv L X R (h ≫ L.map p) =
      (hoFunctor ⋙ isomorphismClasses).map ((ihom X).map p)
        (categoricalLocalizationHomEquiv L X Q h) := by
  obtain ⟨f, rfl⟩ := categoricalLocalization_map_surjective L X Q h
  rw [← L.map_comp, categoricalLocalizationHomEquiv_map, categoricalLocalizationHomEquiv_map,
    post_functionSpaceIsoClass]

end SSet
