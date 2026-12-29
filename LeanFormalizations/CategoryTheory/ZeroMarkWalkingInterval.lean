module

public import LeanFormalizations.CategoryTheory.ZeroMarkAttachment
public import Mathlib.AlgebraicTopology.ModelCategory.Basic

/-!
# Checking the interval in the zero-mark attachment

In the trivial model on integer modules, an enriched weak equivalence in HTT
A.3.2.4 is locally an isomorphism. The strict walking-generator inclusion used
in the concrete pushout lifts even against *all* local isomorphisms. Thus in a
model with the specified weak class it is an admissible cofibration; its right
interval factor can be the identity.

Source inputs: integer modules are a presentable closed symmetric monoidal
category. [HTT A.3.2.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=881)
applies to its trivial base model, in which the weak equivalences are isomorphisms.
We use A.3.2.4 for existence and identification of the enriched model, not a new
Lean model instance. The chart colimit, local pushouts, global strict pushout,
lifting calculation and failure of the comparison are checked here on the actual
module-enriched functors. The chosen global mark is not among the order-respecting
transition marks in A.3.5.11. No refutation of the Grothendieck construction is asserted.
-/

public section
open CategoryTheory Limits MonoidalCategory EnrichedCategory HomotopicalAlgebra MorphismProperty
open LeanFormalizations.IntegerHomEnrichment LeanFormalizations.RankZeroMark
open scoped LeanFormalizations.IntegerHomEnrichment

namespace LeanFormalizations.LowerChartZeroMark
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] strictCategory

/-- Every allowed coefficient block is the tensor unit with its original scalar coordinate. -/
@[expose] def unitBlock (P : Profile) (x y : Obj P) (h : P.rel x y) : hom (Obj P) x y ≅ 𝟙_ V := by
  let e : (x ⟶ y) ≃ₗ[ℤ] ℤ := {
    toFun := Subtype.val, invFun := fun n ↦ ⟨n, Or.inr h⟩,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  exact e.toModuleIso

@[simp] theorem unitBlock_hom_apply (P : Profile) (x y : Obj P) (h : P.rel x y) (f : x ⟶ y) :
    (unitBlock P x y h).hom f = f.val := rfl

/-- On supported slots composition is multiplication in the unit module,
including the two products of the forward and reverse generators of `groupoid`. -/
theorem unitBlock_comp (P : Profile) {x y z : Obj P} (h : P.rel x y) (k : P.rel y z) (f : x ⟶ y) (g : y ⟶ z) :
    (unitBlock P x z (P.trans h k)).hom (f ≫ g) =
      (unitBlock P x y h).hom f * (unitBlock P y z k).hom g := rfl

/-- In particular the reverse walking Hom is genuinely an initial module. -/
def reverseInitial : IsInitial (hom A (right upper) (left upper)) := by
  apply IsInitial.ofUniqueHom (fun _ ↦ 0); intro M f
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro a
  have hz : a = 0 := Subtype.ext (a.property.resolve_right (by decide : ¬ (true ≤ false)))
  rw [hz]; exact map_zero f.hom

private theorem map_eq {B D : Small} {F G : B ⟶ D} (h : F = G) (x y : B) :
    F.map x y ≫ eqToHom (by rw [h]) = G.map x y := by subst G; exact Category.comp_id _

/-- Any square on the strict walking-generator inclusion lifts against a functor
with isomorphic Hom maps. Its upper leg has already supplied both object lifts. -/
theorem q_lifts_local_iso {X Y : Small} (p : X ⟶ Y) (loc : ∀ x y, IsIso (p.map x y)) : HasLiftingProperty q p := by
  constructor; intro a b s
  obtain ⟨b₀,bm,bi,bc⟩ := b
  have eqo : b₀ = fun x : G ↦ p.obj (a.obj (show A from x)) :=
    funext fun x ↦ (congrArg (fun F : arrow ⟶ Y ↦ F.obj (show A from x)) s.w).symm
  subst b₀
  let O (x : G) := a.obj (show A from x)
  let k (x y : G) := bm x y ≫ inv (p.map (O x) (O y))
  have wk (x y : G) : k x y ≫ p.map (O x) (O y) = bm x y := by simp [k]
  let d : groupoid ⟶ X := {
    obj := O, map := k,
    map_id := fun x ↦ (cancel_mono (p.map (O x) (O x))).1 (by
      rw [Category.assoc, wk, bi]; exact (p.map_id _).symm),
    map_comp := fun x y z ↦ (cancel_mono (p.map (O x) (O z))).1 (by
      rw [Category.assoc, wk, bc, Category.assoc, p.map_comp, tensorHom_comp_tensorHom_assoc, wk x y, wk y z]) }
  refine CommSq.HasLift.mk' ⟨d, EnrichedFunctor.ext V (fun _ ↦ rfl) (fun x y ↦ ?_),
    EnrichedFunctor.ext V (fun _ ↦ rfl) (fun x y ↦ (Category.comp_id _).trans (wk x y))⟩
  change (q.map x y ≫ k _ _) ≫ 𝟙 _ = a.map x y
  rw [Category.comp_id]; apply (cancel_mono (p.map (a.obj x) (a.obj y))).1
  rw [Category.assoc]
  have e := map_eq s.w x y
  change (a.map x y ≫ p.map (a.obj x) (a.obj y)) ≫ 𝟙 _ = q.map x y ≫ bm _ _ at e
  exact (congrArg (q.map x y ≫ ·) (wk (q.obj x) (q.obj y))).trans (e.symm.trans (Category.comp_id _))

/-- The comparison with the source interval's cofibrancy requirement: it is
enough for model weak equivalences to be isomorphisms on the original Hom modules. -/
theorem q_cofibration [ModelCategory Small]
    (homIso : ∀ {X Y : Small} (p : X ⟶ Y) [WeakEquivalence p], ∀ x y, IsIso (p.map x y)) : Cofibration q := by
  rw [cofibration_iff, ← trivialFibrations_llp]
  intro X Y p hp
  let _ := ((mem_trivialFibrations_iff _).1 hp).2
  exact q_lifts_local_iso p (homIso p)

/-- For the singleton global mark, choose the ordinary identity leg as the coproduct injection. -/
@[expose] def oneCopy (B : Small) : Cofan (fun _ : Unit ↦ B) := Cofan.mk B (fun _ ↦ 𝟙 B)

def oneCopyIsColimit (B : Small) : IsColimit (oneCopy B) := Cofan.IsColimit.mk _
  (fun s ↦ s.inj ()) (fun _ ⟨⟩ ↦ Category.id_comp _) (fun _ m h ↦ (Category.id_comp m).symm.trans (h ()))

/-- The pushout is not even abstractly isomorphic to the vertex of the
unmarked chart colimit: both pushed-out objects are now isomorphic. -/
theorem not_iso_colimits : ¬ Nonempty (original ≅ killed) := by
  rintro ⟨e⟩
  let x := e.hom.obj (left separate)
  let y := e.hom.obj (right separate)
  let k : (show Killed from x) ≅ (show Killed from y) := ⟨0,0,Subsingleton.elim ..,Subsingleton.elim ..⟩
  have hit := (ForgetEnrichment.equivInverse V Killed).mapIso k
  apply no_descent e.hom ⟨hit⟩
  exact ⟨e.inv, fun a ↦ by simp⟩

/-- The discrepancy is independent of choices of colimit representatives: even
an isomorphism forgetting the legs cannot compare these two colimits. -/
theorem no_iso_to_global_pushout {T : Small} {p : original ⟶ T} {t : groupoid ⟶ T}
    (h : IsPushout ψ q p t) {s : Cocone charts} (hs : IsColimit s) : ¬ Nonempty (s.pt ≅ T) := by
  rintro ⟨e⟩
  exact not_iso_colimits ⟨originalIsColimit.coconePointUniqueUpToIso hs ≪≫ e ≪≫
    h.isColimit.coconePointUniqueUpToIso strictPushout.isColimit⟩

end
end LeanFormalizations.LowerChartZeroMark
