module

public import LeanFormalizations.CategoryTheory.LocalizedBatchInversion
public import LeanFormalizations.Quasicategories.WalkingInversion

/-!
# Localized restriction for a family of marked simplicial functors

[HTT A.3.5.3–5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=910)
uses a cofibrant interval over the strict walking equivalence. Here the model
on simplicial categories, the identification of the generating injectives,
left properness and the strict inversion test are inputs. The mapping property
is derived from them; this is not a construction of the model or a proof of
the Dwyer–Kan invertibility hypothesis.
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

/-- The specified forward generator is an isomorphism on components after
strict inversion. It is detected by the collapse to the point. -/
theorem mark_invert : Mark invert.{u} := by
  apply mark_reflect invert contract generating_rlp_contract
  have h := homMk_id (C := pointShape.{u}) PUnit.unit
  change IsIso (homMk (C := pointShape.{u}) (x := PUnit.unit) (y := PUnit.unit) ((eId SSet (C := pointShape.{u}) PUnit.unit).app _ PUnit.unit))
  rw [h]; infer_instance

/-- In the intended model a weak equivalence reflects isomorphisms of components.
This version only asks for that reflection on the particular comparison functor. -/
theorem mark_of_reflects {X Y : SCat.{u}} (m : ArrowShape ⟶ X) (w : X ⟶ Y)
    [(componentFunctor w).ReflectsIsomorphisms] (h : Mark (m ≫ w)) : Mark m := by
  let e := homMk (x := m.obj .source) (y := m.obj .target) ((m.map .source .target).app _ PUnit.unit)
  let _ : IsIso ((componentFunctor w).map e) := h
  exact isIso_of_reflects_iso e (componentFunctor w)

variable [ModelCategory SCat.{u}]
  [(weakEquivalences SCat.{u}).IsStableUnderCobaseChangeAgainst (cofibrations SCat.{u})]
  (gen : Generates.{u}) (invTest : CofTest invert.{u} Mark)

/-- Use a model factorization of the actual walking map, keeping its specified source and target. -/
abbrev replacement := factorizationData (cofibrations SCat.{u}) (trivialFibrations SCat.{u}) invert

instance : Cofibration replacement.{u}.i := (cofibration_iff _).2 replacement.hi

include gen invTest in
/-- Both inputs at the derived interval come from the original strict test and
the generating-injective right factor, not a family-level inversion assumption. -/
theorem interval_inputs : Mark replacement.{u}.i ∧ AllTest replacement.i Mark := by
  let R := replacement.{u}
  let _ : WeakEquivalence R.p := (mem_trivialFibrations_iff _).1 R.hp |>.2
  have hp : generatingCofibrations.rlp R.p := gen.symm ▸ R.hp
  exact ⟨mark_reflect R.i R.p hp (R.fac.symm ▸ mark_invert),
    (strict_iff_derived gen R.i R.p R.fac).1 invTest⟩

omit [(weakEquivalences SCat.{u}).IsStableUnderCobaseChangeAgainst (cofibrations SCat.{u})] in
theorem arrow_cofibrant (gen : Generates.{u}) : IsCofibrant ArrowShape.{u} := by
  let _ := point_cofibrant gen
  let _ := (endpoints_cofibration gen).1
  exact isCofibrant_of_cofibration (atObject (C := ArrowShape) .source)

variable {I : Type w} [HasCoproductsOfShape I SCat.{u}] {C D : SCat.{u}} (ψ : I → (ArrowShape ⟶ C))

/-- The actual family pushout, with no identifications among the indices. -/
abbrev localization := obj replacement.i (Sigma.desc ψ)
abbrev inclusion : C ⟶ localization ψ := unit replacement.i (Sigma.desc ψ)

include gen invTest in
/-- Strict extensions to a fibrant target are detected on each original marked arrow. -/
theorem strict_extension [IsFibrant D] (a : C ⟶ D) :
    (∃ b : localization ψ ⟶ D, inclusion ψ ≫ b = a) ↔ ∀ i, Mark (ψ i ≫ a) := by
  obtain ⟨hj, test⟩ := interval_inputs gen invTest
  simpa only [mark, Sigma.ι_comp_desc] using strict_iff replacement.i (Sigma.desc ψ) Mark (fun m p hm ↦ mark_post m p hm) hj test a

variable {H : Type*} [Category* H] (Q : SCat.{u} ⥤ H) [Q.IsLocalization (weakEquivalences SCat.{u})]

include gen invTest in
/-- On localized Hom sets restriction is injective. For any fibrant replacement
of the target, its image consists exactly of those classes whose marked composites
are invertible on components, tested on every representative. -/
theorem mapping_property {Y : SCat.{u}} (r : D ⟶ Y) [WeakEquivalence r] [IsFibrant Y] :
    Function.Injective (fun b : Q.obj (localization ψ) ⟶ Q.obj D ↦ Q.map (inclusion ψ) ≫ b) ∧
    ∀ h : Q.obj C ⟶ Q.obj D, (∃ b, Q.map (inclusion ψ) ≫ b = h) ↔
      ∀ (i : I) (m : ArrowShape ⟶ Y), Q.map m = Q.map (ψ i) ≫ h ≫ Q.map r → Mark m := by
  obtain ⟨hj, test⟩ := interval_inputs gen invTest
  let _ := arrow_cofibrant gen
  simpa only [mark, Sigma.ι_comp_desc] using localized_mapping Q replacement.i (Sigma.desc ψ) Mark (fun m p hm ↦ mark_post m p hm) hj test r

include gen invTest in
/-- For another interval with a weak right factor that reflects isomorphisms
on components, the criterion uses that interval's *own* original pushout. -/
theorem mapping_property_of_interval {E Y : SCat.{u}} (j : ArrowShape ⟶ E) [Cofibration j]
    (w : E ⟶ IsoShape) [WeakEquivalence w] [(componentFunctor w).ReflectsIsomorphisms]
    (fac : j ≫ w = invert) (r : D ⟶ Y) [WeakEquivalence r] [IsFibrant Y] :
    Function.Injective (fun b : Q.obj (obj j (Sigma.desc ψ)) ⟶ Q.obj D ↦ Q.map (unit j (Sigma.desc ψ)) ≫ b) ∧
    ∀ h : Q.obj C ⟶ Q.obj D, (∃ b, Q.map (unit j (Sigma.desc ψ)) ≫ b = h) ↔
      ∀ (i : I) (m : ArrowShape ⟶ Y), Q.map m = Q.map (ψ i) ≫ h ≫ Q.map r → Mark m := by
  let _ := arrow_cofibrant gen
  have hj := mark_of_reflects j w (fac.symm ▸ mark_invert)
  have ht : AllTest j Mark := (strict_iff_derived gen j w fac).1 invTest
  simpa only [mark, Sigma.ι_comp_desc] using localized_mapping Q j (Sigma.desc ψ) Mark (fun m p hm ↦ mark_post m p hm) hj ht r

omit [HasCoproductsOfShape I SCat.{u}] in
include gen invTest in
/-- Invertibility of the specified component arrow is unchanged on replacing
its classifier by another representative of the same localized arrow. -/
theorem mark_congr {Y : SCat.{u}} [IsFibrant Y] {m n : ArrowShape ⟶ Y}
    (e : Q.map m = Q.map n) : Mark m ↔ Mark n := by
  let _ := arrow_cofibrant gen
  obtain ⟨hj,ht⟩ := interval_inputs gen invTest
  have go {a b : ArrowShape ⟶ Y} (h : Q.map a = Q.map b) (ha : Mark a) : Mark b := by
    let _ := ht a ha
    obtain ⟨k,hk⟩ := single_extension replacement.i a
    obtain ⟨k',hk',_⟩ := rectify Q replacement.i k b ((congrArg Q.map hk).trans h)
    rw [← hk']; exact mark_post _ _ hj
  exact ⟨go e,go e.symm⟩

include gen invTest in
/-- Equivalently, one may check *any one* representing arrow for each mark. -/
theorem image_of_representatives {Y : SCat.{u}} (r : D ⟶ Y) [WeakEquivalence r] [IsFibrant Y]
    (h : Q.obj C ⟶ Q.obj D) (m : I → (ArrowShape ⟶ Y))
    (hm : ∀ i, Q.map (m i) = Q.map (ψ i) ≫ h ≫ Q.map r) :
    (∃ b, Q.map (inclusion ψ) ≫ b = h) ↔ ∀ i, Mark (m i) := by
  rw [(mapping_property gen invTest ψ Q r).2]
  exact ⟨fun e i ↦ e i _ (hm i), fun e i n hn ↦ (mark_congr gen invTest Q ((hm i).trans hn.symm)).1 (e i)⟩

include gen invTest in
/-- For a strict map into the original target, a fibrant replacement reflecting
component isomorphisms identifies the derived image test with the original
component maps on the marked arrows. -/
theorem image_of_map {Y : SCat.{u}} (r : D ⟶ Y) [WeakEquivalence r] [IsFibrant Y]
    [(componentFunctor r).ReflectsIsomorphisms] (a : C ⟶ D) :
    (∃ b, Q.map (inclusion ψ) ≫ b = Q.map a) ↔ ∀ i, Mark (ψ i ≫ a) := by
  rw [image_of_representatives gen invTest ψ Q r (Q.map a) (fun i ↦ (ψ i ≫ a) ≫ r)
    (fun i ↦ by simp only [Q.map_comp, Category.assoc])]
  exact forall_congr' fun i ↦ ⟨mark_of_reflects _ r, mark_post _ r⟩

include gen in
omit [HasCoproductsOfShape I SCat.{u}] [(weakEquivalences SCat.{u}).IsStableUnderCobaseChangeAgainst (cofibrations SCat.{u})] in
/-- Each evaluation used in the image criterion has a representative; the test
cannot hold merely because the class comes from a noncofibrant source `C`. -/
theorem representative {Y : SCat.{u}} [IsFibrant Y] (r : D ⟶ Y) (h : Q.obj C ⟶ Q.obj D) (i : I) :
    ∃ m : ArrowShape ⟶ Y, Q.map m = Q.map (ψ i) ≫ h ≫ Q.map r := by
  let _ := arrow_cofibrant gen
  exact map_surjective_of_isLocalization Q _ _ _

end
end LeanFormalizations.Quasicategories.WalkingFamilyLocalization
