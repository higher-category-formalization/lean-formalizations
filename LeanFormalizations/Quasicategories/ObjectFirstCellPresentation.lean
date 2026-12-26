module

public import LeanFormalizations.Quasicategories.ObjectFirstCofibration
public import LeanFormalizations.CategoryTheory.SmallObjectSubfamily
public import Mathlib.AlgebraicTopology.ModelCategory.Basic

/-!
# Adjoin the missing objects before attaching walking hom cells

Given an actual map `G : A ⟶ B` in the mixed generating left class, first adjoin a
point for *each object outside the image*. The map from this coproduct to `B` has
walking-only LLP. Thus a small-object cardinal for the original generators gives
a walking-only presentation up to retract, under that very coproduct. This achieves
the reduction of [HTT A.3.2.24](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap0-appendix.tex#L3593-L3619)
without sorting an existing ordinal or assuming its new-object labels are distinct.
-/

@[expose] public section
open CategoryTheory Limits HomotopicalAlgebra EnrichedCategory MorphismProperty
open scoped Simplicial

universe u w

namespace LeanFormalizations.Quasicategories.ObjectFirstCofibration
open RightMappingComparison SimplicialWalkingArrow SimplicialCategoryGenerators
attribute [local instance] enrichedFunctorCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- The actual walking boundaries, including the empty boundary in dimension zero. -/
abbrev cell (n : ℕ) := walkingSimplicialArrow.{u}.map ∂Δ[n].ι
/-- The generating morphism property, with no object generator. -/
abbrev homCells := ofHoms cell.{u}

theorem homCells_le : homCells.{u} ≤ generatingCofibrations := by
  rintro _ _ _ ⟨n⟩; exact .boundary n

/-- Right lifting against the hom cells imposes no object-surjectivity condition. -/
theorem homCells_rlp {X Y : SCat.{u}} (p : X ⟶ Y) : homCells.rlp p ↔
    ∀ x y, (monomorphisms SSet.{u}).rlp (p.map x y) := by
  constructor
  · intro h x y; rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact (hasLiftingProperty_walkingArrow_iff ∂Δ[n].ι p).1 (h _ (.mk n)) x y
  · rintro h _ _ _ ⟨n⟩; apply (hasLiftingProperty_walkingArrow_iff _ p).2
    exact fun x y ↦ h x y ∂Δ[n].ι (monomorphisms.infer_property _)


/-- The hom-only left class consists exactly of the bijective-on-objects members of
the mixed left class. Testing against reindexing along `G.obj` forces surjectivity;
in the converse direction bijectivity fixes the only possible object function. -/
theorem homLeft_iff {A B : SCat.{u}} (G : A ⟶ B) :
    homCells.rlp.llp G ↔ mixedLeft G ∧ Function.Bijective G.obj := by
  classical
  constructor
  · intro h
    have mixed := (antitone_llp (antitone_rlp homCells_le) _) h
    refine ⟨mixed, objects_injective G mixed, ?_⟩
    let p := FixedObjectSimplicialEnrichment.reindexComparison G.obj
    have hp := (homCells_rlp p).2 fun _ _ ↦ rlp_of_isIso _ (𝟙 _)
    let a := intoLabels G.obj G id rfl
    let sq : CommSq a G p (𝟙 B) := ⟨(intoLabels_forget ..).trans (Category.comp_id G).symm⟩
    obtain ⟨l⟩ := ((h p hp).sq_hasLift sq).exists_lift
    exact fun b ↦ ⟨l.l.obj b, congrArg (fun F : B ⟶ B ↦ F.obj b) l.fac_right⟩
  · rintro ⟨h, inj, sur⟩ X Y p hp
    refine ⟨fun {a d} w ↦ ?_⟩
    let s (y : B) := a.obj ((sur y).choose)
    have old (x : A) : s (G.obj x) = a.obj x := congrArg a.obj (inj (sur _).choose_spec)
    have over (y : B) : p.obj (s y) = d.obj y := by
      obtain ⟨x,rfl⟩ := sur y
      rw [old]; exact congrArg (fun F : A ⟶ Y ↦ F.obj x) w.w
    obtain ⟨l,_⟩ := prescribes G h w ((homCells_rlp p).1 hp) s old over
    exact ⟨⟨l⟩⟩

variable {A B : SCat.{u}} (G : A ⟶ B)

/-- Only missing *objects*, not missing isomorphism classes. -/
abbrev Missing := {b : B // b ∉ Set.range G.obj}
/-- One enriched point for each new label. -/
abbrev points (_ : Missing G) := pointShape.{u}

section Adjoin
variable [HasCoproduct (points G)] [HasBinaryCoproduct A (∐ points G)]

/-- The intermediate source in the object-first factorization. -/
abbrev source := A ⨿ ∐ points G
/-- The inclusion of the entire old category. -/
abbrev old : A ⟶ source G := coprod.inl
/-- The point selecting a particular new label in the intermediate source. -/
abbrev slot (i : Missing G) : pointShape ⟶ source G := Sigma.ι (points G) i ≫ coprod.inr

/-- The part of `G` left after adjoining the actual missing labels. -/
def remaining : source G ⟶ B := coprod.desc G (Sigma.desc (fun i : Missing G ↦ atObject i.val))

@[reassoc (attr := simp)] theorem old_remaining : old G ≫ remaining G = G := coprod.inl_desc ..

@[reassoc (attr := simp)] theorem slot_remaining (i : Missing G) : slot G i ≫ remaining G = atObject i.val := by
  simp [slot, remaining]

theorem source_ext {T : SCat.{u}} {f g : source G ⟶ T} (ho : old G ≫ f = old G ≫ g)
    (hn : ∀ i, slot G i ≫ f = slot G i ≫ g) : f = g := by
  apply coprod.hom_ext ho
  apply Sigma.hom_ext; intro i; simpa [slot] using hn i

/-- The first leg attaches just points; nothing about the homs of the target is needed here. -/
theorem old_left : mixedLeft (old G) := by
  intro X Y p hp
  obtain ⟨sur, _⟩ := (rlp_generatingCofibrations_iff p).1 hp
  refine ⟨fun {a d} w ↦ ?_⟩
  let s (i : Missing G) := (sur ((slot G i ≫ d).obj PUnit.unit)).choose
  let l := coprod.desc a (Sigma.desc fun i : Missing G ↦ atObject (s i))
  have hl : old G ≫ l = a := coprod.inl_desc ..
  have hn (i : Missing G) : slot G i ≫ l = atObject (s i) := by simp [slot,l]
  refine CommSq.HasLift.mk' ⟨l, hl, source_ext G ?_ ?_⟩
  · rw [← Category.assoc, hl, w.w]
  · intro i; rw [← Category.assoc, hn]; exact (pointFunctorEquiv Y).injective (sur _).choose_spec

/-- The other leg has LLP even when the right map misses objects: the square itself
already specifies a lift of every old and every new label. -/
theorem remaining_homLeft (hG : mixedLeft G) : homCells.rlp.llp (remaining G) := by
  intro X Y p hp
  refine ⟨fun {a d} w ↦ ?_⟩
  let f := old G ≫ a
  let new (i : Missing G) := (slot G i ≫ a).obj PUnit.unit
  let s := extendLabels G.obj f.obj new
  have o (x : A) : s (G.obj x) = f.obj x := extend_old G.obj (objects_injective G hG) _ _ x
  have n (i : Missing G) : s i.val = new i := extend_new ..
  have sq : CommSq f G p d := ⟨by change (old G ≫ a) ≫ p = _; rw [Category.assoc, w.w, old_remaining_assoc]⟩
  have sb (b : B) : p.obj (s b) = d.obj b := by
    by_cases h : b ∈ Set.range G.obj
    · obtain ⟨x,rfl⟩ := h; rw [o]; exact congrArg (fun F : A ⟶ Y ↦ F.obj x) sq.w
    · let i : Missing G := ⟨b,h⟩
      have hsq : (slot G i ≫ a) ≫ p = atObject i.val ≫ d := by
        rw [Category.assoc, w.w, ← Category.assoc, slot_remaining G i]
      exact (congrArg p.obj (n i)).trans (congrArg (fun F : pointShape ⟶ Y ↦ F.obj PUnit.unit) hsq)
  obtain ⟨z,hz⟩ := prescribes G hG sq ((homCells_rlp p).1 hp) s o sb
  refine CommSq.HasLift.mk' ⟨z.l, source_ext G ?_ ?_, z.fac_right⟩
  · rw [old_remaining_assoc]; exact z.fac_left
  · intro i; rw [← Category.assoc, slot_remaining G i]; apply (pointFunctorEquiv X).injective
    exact (congrFun hz i.val).trans (n i)

/-- The second leg also lies in the mixed class. -/
theorem remaining_left (hG : mixedLeft G) : mixedLeft (remaining G) :=
  ((homLeft_iff _).1 (remaining_homLeft G hG)).1

theorem remaining_bijective (hG : mixedLeft G) : Function.Bijective (remaining G).obj :=
  ((homLeft_iff _).1 (remaining_homLeft G hG)).2

/-- The first leg agrees with the given old map, and the second is a bijective-on-objects
model cofibration when the supplied model has the original generating injectives. -/
theorem model_factorization [ModelCategory SCat.{u}] (gen : generatingCofibrations.rlp = trivialFibrations SCat.{u})
    [Cofibration G] : Cofibration (old G) ∧ Cofibration (remaining G) ∧ Function.Bijective (remaining G).obj := by
  have criterion {T S : SCat.{u}} (f : T ⟶ S) : Cofibration f ↔ mixedLeft f := by
    rw [cofibration_iff, ← trivialFibrations_llp, ← gen]
  have hg := (criterion G).1 inferInstance
  exact ⟨(criterion _).2 (old_left G), (criterion _).2 (remaining_left G hg), remaining_bijective G hg⟩

/-- The mixed small-object cardinal is sufficient. The second leg is a retract of a
literal hom-only boundary complex, with both source legs the identity of the adjoined source. -/
theorem remaining_presentation (hG : mixedLeft G) (κ : Cardinal.{w}) [Fact κ.IsRegular] [OrderBot κ.ord.ToType]
    [generatingCofibrations.{u}.IsCardinalForSmallObjectArgument κ] :
    ∃ (T : SCat.{u}) (i : source G ⟶ T) (c : RelativeCellComplex.{w} (fun _ : κ.ord.ToType ↦ cell.{u}) i)
      (r : RetractArrow (remaining G) i), r.i.left = 𝟙 _ ∧ r.r.left = 𝟙 _ ∧
      i ≫ r.r.right = remaining G ∧ Function.Bijective i.obj ∧ Function.Bijective r.r.right.obj ∧
      homCells.rlp r.r.right ∧ c.incl.app ⊥ ≫ r.r.right = c.isoBot.hom ≫ remaining G := by
  let := SmallObjectSubfamily.cardinal_of_le homCells_le.{u} κ
  obtain ⟨c,r,hi,hr,hp,_⟩ := SmallObjectSubfamily.retract_literal cell κ (remaining G) (remaining_homLeft G hG)
  have proj : SmallObject.ιObj homCells κ (remaining G) ≫ r.r.right = remaining G := by
    rw [hp]; exact SmallObject.ιObj_πObj ..
  let i := SmallObject.ιObj homCells κ (remaining G)
  have bij : Function.Bijective i.obj := ((homLeft_iff i).1 (SmallObject.llp_rlp_ιObj ..)).2
  have both : Function.Bijective (r.r.right.obj ∘ i.obj) := by
    change Function.Bijective (i ≫ r.r.right).obj
    rw [proj]; exact remaining_bijective G hG
  refine ⟨_,_,c,r,hi,hr,proj,bij,(Function.Bijective.of_comp_iff _ bij).mp both,?_,?_⟩
  · rw [hp]; exact SmallObject.rlp_πObj ..
  · have eq := congrArg (c.isoBot.hom ≫ ·) c.fac
    simp only [Iso.hom_inv_id_assoc] at eq
    rw [eq, Category.assoc, proj]

end Adjoin
end
end LeanFormalizations.Quasicategories.ObjectFirstCofibration
