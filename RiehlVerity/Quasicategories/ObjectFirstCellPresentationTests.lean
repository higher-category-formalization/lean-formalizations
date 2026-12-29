module

import LeanFormalizations.Quasicategories.ObjectFirstCellPresentation

open CategoryTheory Limits EnrichedCategory MorphismProperty SSet MonoidalCategory Opposite
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.ObjectFirstCellPresentationTests

open RightMappingComparison SimplicialWalkingArrow SimplicialCategoryGenerators ObjectFirstCofibration
attribute [local instance] enrichedFunctorCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

section Labels
private abbrev pair := unitHoms Bool
private def forgetLabel : pair ⟶ pair where
  obj _ := false
  map _ _ := 𝟙 (𝟙_ SSet.{0})
  map_id _ := rfl
  map_comp _ _ _ := rfl
private abbrev addOne := fromEmpty pointShape.{0}
private theorem addOne_left : mixedLeft addOne := fun _ _ _ hp ↦ hp _ .object
private theorem square : CommSq (fromEmpty pair) addOne forgetLabel (atObject (C := pair) false) :=
  ⟨emptyIsInitial.hom_ext _ _⟩

-- The same square admits both choices of object, not merely some diagonal.
-- The right map misses true as a target object and its homs are all identities.
example : ¬ Function.Surjective forgetLabel.obj ∧
    ∃ l r : square.LiftStruct, l.l.obj PUnit.unit = false ∧ r.l.obj PUnit.unit = true ∧ l.l ≠ r.l := by
  have hp : ∀ x y, (monomorphisms SSet.{0}).rlp (forgetLabel.map x y) := fun _ _ ↦ rlp_of_isIso _ (𝟙 _)
  have get (b : Bool) : ∃ l : square.LiftStruct, l.l.obj = fun _ ↦ b :=
    prescribes addOne addOne_left square hp (fun _ ↦ b) (fun x ↦ nomatch x) (fun _ ↦ rfl)
  obtain ⟨l,hl⟩ := get false
  obtain ⟨r,hr⟩ := get true
  refine ⟨fun h ↦ Bool.false_ne_true (h true).choose_spec, l,r, congrFun hl _, congrFun hr _, fun e ↦ ?_⟩
  exact Bool.false_ne_true ((congrFun hl PUnit.unit).symm.trans
    ((congrArg (fun f : pointShape ⟶ pair ↦ f.obj PUnit.unit) e).trans (congrFun hr _)))
end Labels

section Attachment
private abbrev U := 𝟙_ SSet.{0}
private abbrev K : U.Subcomplex := ⊥
private abbrev Disc := asSCat (K : SSet.{0})
private abbrev W := asSCat U
private abbrev first := atObject (C := Disc) .source
private abbrev last := atObject (C := Disc) .target
private abbrev addHom := walkingSimplicialArrow.map K.ι
private abbrev G := first ≫ addHom

-- The walking category of the empty hom is an actual two-point coproduct.
private def pairOf {X : SCat.{0}} (f g : pointShape ⟶ X) :=
  (markedFunctorEquiv (K : SSet.{0}) (f.obj PUnit.unit) (g.obj PUnit.unit)).symm (Subcomplex.isInitialBot.to _)
private theorem pair_ext {X : SCat.{0}} {f g : Disc ⟶ X} (h₀ : f.obj .source = g.obj .source)
    (h₁ : f.obj .target = g.obj .target) : f = g := by
  let fm : MarkedEnrichedFunctor (A := Disc) .source .target (g.obj .source) (g.obj .target) := ⟨f,h₀,h₁⟩
  let gm : MarkedEnrichedFunctor (A := Disc) .source .target (g.obj .source) (g.obj .target) := ⟨g,rfl,rfl⟩
  exact congrArg Subtype.val (show fm = gm from (markedFunctorEquiv (K : SSet.{0}) _ _).injective
    (Subcomplex.isInitialBot.hom_ext _ _))

-- For a fold of two *discrete* labels the prescription condition alone holds:
-- compatibility forces both old values to agree. This does not give ordinary LLP.
private def fold : Disc ⟶ pointShape where
  obj _ := PUnit.unit
  map _ _ := CartesianMonoidalCategory.toUnit _
  map_id _ := CartesianMonoidalCategory.toUnit_unique ..
  map_comp _ _ _ := CartesianMonoidalCategory.toUnit_unique ..

example : Prescribes fold ∧ ¬ mixedLeft fold := by
  refine ⟨?_, fun h ↦ ?_⟩
  · intro X Y a p d w _ s hs hd
    let l := atObject (s PUnit.unit)
    refine ⟨⟨l, pair_ext (hs .source) (hs .target), (pointFunctorEquiv Y).injective (hd PUnit.unit)⟩, ?_⟩
    funext i; cases i; rfl
  · have eq : (SimplicialWalkingArrow.source (K := (K : SSet.{0}))) = .target := objects_injective fold h rfl
    cases eq

private theorem first_left : mixedLeft first := by
  intro X Y p hp
  have sur := ((rlp_generatingCofibrations_iff p).1 hp).1
  refine ⟨fun {a b} sq ↦ ?_⟩
  obtain ⟨y,hy⟩ := sur (b.obj .target)
  let l := pairOf a (atObject y)
  refine CommSq.HasLift.mk' ⟨l.val, (pointFunctorEquiv X).injective l.property.1, pair_ext ?_ ?_⟩
  · exact (congrArg p.obj l.property.1).trans (congrArg (fun F : pointShape ⟶ Y ↦ F.obj PUnit.unit) sq.w)
  · exact (congrArg p.obj l.property.2).trans hy

private theorem G_left : mixedLeft G := by
  apply generatingCofibrations.rlp.llp.comp_mem _ _ first_left
  intro X Y p hp
  exact (hasLiftingProperty_walkingArrow_iff K.ι p).2 fun x y ↦
    ((rlp_generatingCofibrations_iff p).1 hp).2 x y K.ι (monomorphisms.infer_property _)

private def extra : Missing G := ⟨.target, by rintro ⟨x,h⟩; cases h⟩
private instance : Subsingleton (Missing G) := ⟨fun x y ↦ by
  obtain ⟨(_ | _),hx⟩ := x <;> obtain ⟨(_ | _),hy⟩ := y
  all_goals first | exact (hx ⟨PUnit.unit,rfl⟩).elim | exact (hy ⟨PUnit.unit,rfl⟩).elim | rfl⟩
private def singletonCofan : Cofan (points G) := Cofan.mk pointShape (fun _ ↦ 𝟙 _)
private def singletonColim : IsColimit singletonCofan := Cofan.IsColimit.mk singletonCofan (fun s ↦ s.inj extra)
  (fun s i ↦ by obtain rfl : i = extra := Subsingleton.elim ..; exact Category.id_comp _)
  (fun s m h ↦ (Category.id_comp m).symm.trans (h extra))
private instance : HasCoproduct (points G) := ⟨⟨⟨singletonCofan, singletonColim⟩⟩⟩
private def onePoint : ∐ points G ≅ pointShape := (colimit.isColimit _).coconePointUniqueUpToIso singletonColim
private def splitCofan : BinaryCofan pointShape (∐ points G) := BinaryCofan.mk first (onePoint.hom ≫ last)
private def splitColim : IsColimit splitCofan := BinaryCofan.IsColimit.mk splitCofan
  (fun f g ↦ (pairOf f (onePoint.inv ≫ g)).val)
  (fun f g ↦ (pointFunctorEquiv _).injective (pairOf f (onePoint.inv ≫ g)).property.1)
  (fun f g ↦ by
    have h : last ≫ (pairOf f (onePoint.inv ≫ g)).val = onePoint.inv ≫ g :=
      (pointFunctorEquiv _).injective (pairOf f (onePoint.inv ≫ g)).property.2
    change (onePoint.hom ≫ last) ≫ _ = _; rw [Category.assoc,h,Iso.hom_inv_id_assoc])
  (fun f g d h₀ h₁ ↦ by
    have h : last ≫ d = onePoint.inv ≫ g := by
      change (onePoint.hom ≫ last) ≫ d = g at h₁
      rw [← h₁]; simp
    apply pair_ext
    · exact (congrArg (fun F : pointShape ⟶ _ ↦ F.obj PUnit.unit) h₀).trans (pairOf f _).property.1.symm
    · exact (congrArg (fun F : pointShape ⟶ _ ↦ F.obj PUnit.unit) h).trans (pairOf f _).property.2.symm)
private instance : HasBinaryCoproduct pointShape (∐ points G) := ⟨⟨⟨splitCofan,splitColim⟩⟩⟩

private def colour : source G ⟶ Disc := coprod.desc first (Sigma.desc fun _ ↦ last)

-- Adjoining the new target object does not already create the arrow. A putative
-- inverse to the remaining map would send the unit forward hom into the empty hom.
example : Function.Bijective (remaining G).obj ∧ homCells.rlp.llp (remaining G) ∧ ¬ IsIso (remaining G) := by
  refine ⟨remaining_bijective G G_left, remaining_homLeft G G_left, fun hi ↦ ?_⟩
  let t := inv (remaining G) ≫ colour
  have h₀ : G ≫ t = first := calc
    _ = (old G ≫ remaining G) ≫ t := congrArg (· ≫ t) (old_remaining G).symm
    _ = old G ≫ colour := by rw [Category.assoc]; exact congrArg (old G ≫ ·) (IsIso.hom_inv_id_assoc _ _)
    _ = first := coprod.inl_desc ..
  have h₁ : atObject extra.val ≫ t = last := calc
    _ = (slot G extra ≫ remaining G) ≫ t := congrArg (· ≫ t) (slot_remaining G extra).symm
    _ = slot G extra ≫ colour := by rw [Category.assoc]; exact congrArg (slot G extra ≫ ·) (IsIso.hom_inv_id_assoc _ _)
    _ = last := by simp [slot, colour]
  let sx := congrArg (fun F : pointShape ⟶ Disc ↦ F.obj PUnit.unit) h₀
  let sy := congrArg (fun F : pointShape ⟶ Disc ↦ F.obj PUnit.unit) h₁
  let z := homMap t (a := SimplicialWalkingArrow.source (K := U)) (b := .target) sx sy
  exact ((z.app (op ⦋0⦌) PUnit.unit).property).elim

end Attachment

-- Riehl–Verity C.2.ii(ii): with factorization and lifting in hand, closure of
-- *both* original classes under retracts is equivalent to both orthogonality equations.
example {C : Type*} [Category* C] (L R : MorphismProperty C) [L.HasFactorization R]
    (h : ∀ {A B X Y : C} (i : A ⟶ B) (p : X ⟶ Y), L i → R p → HasLiftingProperty i p) :
    (L.rlp = R ∧ R.llp = L) ↔ L.IsStableUnderRetracts ∧ R.IsStableUnderRetracts := by
  constructor
  · rintro ⟨hr,hl⟩
    exact ⟨hl ▸ inferInstanceAs (R.llp.IsStableUnderRetracts), hr ▸ inferInstanceAs (L.rlp.IsStableUnderRetracts)⟩
  · rintro ⟨hl,hr⟩
    have wfs := IsWeakFactorizationSystem.mk' L R h
    exact ⟨wfs.rlp, wfs.llp⟩

end
end LeanFormalizations.Quasicategories.ObjectFirstCellPresentationTests
