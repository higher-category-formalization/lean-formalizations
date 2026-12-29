module

public import LeanFormalizations.InfinityCosmos.JointAdjunctionRepresentatives
import RiehlVerity.InfinityCosmos.SmotheringAdjunctions
import RiehlVerity.InfinityCosmos.SmotheringEquivalences
import all LeanFormalizations.Quasicategories.SimplicialCategoryGeneratingLifts
import all LeanFormalizations.InfinityCosmos.JointAdjunctionRepresentatives

/-!
# Keeping one representative fixed in the joint adjunction locus

[A2, §§1–2](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md)
and Riehl–Verity, [Elements, Definition 2.1.1](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=54).
The strict fiber of either projection consists of a whole component of
the opposite eligible space. This records compatibility of the two cells.
There are no chosen triangle witnesses or higher coherences here.
-/

@[expose] public section

open CategoryTheory Limits SimplicialCategory MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory (fst snd tensorHom_fst tensorHom_snd tensorProductIsBinaryProduct)
open scoped Bicategory Simplicial SSet.modelCategoryQuillen

universe v u w

namespace LeanFormalizations.InfinityCosmos.JointProjectionFibers

open HomotopyTwoCategory Quasicategories

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  [Quasicategory (sHom X X)] [Quasicategory (sHom Y Y)]

local notation "U" => (eligibleUnitRepresentatives f g : SSet)
local notation "V" => (eligibleCounitRepresentatives f g : SSet)
local notation "J" => jointAdjunctionRepresentatives f g

/-- Retain the actual unit and forget the counit. -/
abbrev unit : (J : SSet.{v}) ⟶ U := (J).ι ≫ fst U V

/-- Retain the actual counit and forget the unit. -/
abbrev counit : (J : SSet.{v}) ⟶ V := (J).ι ≫ snd U V

/-- A component as a full simplicial subset of a space. -/
abbrev part {T : SSet.{v}} (c : π₀ T) := componentSubcomplex (· = c)

local notation "E" => jointAdjunctionComponentsEquiv f g

/-- Forgetting the counit is bijective on components. -/
theorem unit_bijective : Function.Bijective (mapπ₀ (unit f g)) := by
  constructor
  · intro x y h
    apply (E).injective
    rw [unit, mapπ₀_comp_apply, mapπ₀_comp_apply] at h
    have e : (E x).unit = (E y).unit := by
      rw [jointAdjunctionComponentsEquiv_unit, jointAdjunctionComponentsEquiv_unit, h]
    exact Bicategory.Adjunction.ext e (counit_eq_of_unit_eq _ _ e)
  · intro x
    obtain ⟨a, ha⟩ := (eligibleUnitComponentsEquiv f g x).property
    obtain ⟨c, rfl⟩ := (E).surjective a
    refine ⟨c, (eligibleUnitComponentsEquiv f g).injective (Subtype.ext ?_)⟩
    rw [unit, mapπ₀_comp_apply, ← jointAdjunctionComponentsEquiv_unit]
    exact ha

/-- Forgetting the unit is bijective on components. -/
theorem counit_bijective : Function.Bijective (mapπ₀ (counit f g)) := by
  constructor
  · intro x y h
    apply (E).injective
    rw [counit, mapπ₀_comp_apply, mapπ₀_comp_apply] at h
    have e : (E x).counit = (E y).counit := by
      rw [jointAdjunctionComponentsEquiv_counit, jointAdjunctionComponentsEquiv_counit, h]
    exact Bicategory.Adjunction.ext (unit_eq_of_counit_eq _ _ e) e
  · intro x
    obtain ⟨a, ha⟩ := (eligibleCounitComponentsEquiv f g x).property
    obtain ⟨c, rfl⟩ := (E).surjective a
    refine ⟨c, (eligibleCounitComponentsEquiv f g).injective (Subtype.ext ?_)⟩
    rw [counit, mapπ₀_comp_apply, ← jointAdjunctionComponentsEquiv_counit]
    exact ha

/-- Both projections are Kan fibrations. -/
theorem fibrations : Fibration (unit f g) ∧ Fibration (counit f g) := by
  have : (U).KanComplex := eligibleUnitRepresentatives_kanComplex f g
  have : (V).KanComplex := eligibleCounitRepresentatives_kanComplex f g
  have h := IsPullback.of_isLimit_binaryFan_of_isTerminal
    (tensorProductIsBinaryProduct U V) terminalIsTerminal
  have : Fibration (fst U V) := (modelCategoryQuillen.fibration_iff _).2
    (modelCategoryQuillen.J.rlp.of_isPullback h.flip
      ((modelCategoryQuillen.fibration_iff (terminal.from V)).1 inferInstance))
  have : Fibration (snd U V) := (modelCategoryQuillen.fibration_iff _).2
    (modelCategoryQuillen.J.rlp.of_isPullback h
      ((modelCategoryQuillen.fibration_iff (terminal.from U)).1 inferInstance))
  have : Fibration (J).ι := jointAdjunctionRepresentatives_fibration f g
  unfold unit counit
  exact ⟨inferInstance, inferInstance⟩

section

variable {A B T : SSet.{v}} (p : T ⟶ A) (q : T ⟶ B)
    (h : IsLimit (BinaryFan.mk p q))
    (hπ : ∀ x y : π₀ T, mapπ₀ p x = mapπ₀ p y → mapπ₀ q x = mapπ₀ q y → x = y)
    (P : π₀ T → Prop)

local notation "I" => componentSubcomplex P

include h hπ in
private theorem slice (hp : Function.Injective (mapπ₀ ((I).ι ≫ p)))
    (c : π₀ (I : SSet.{v})) (z : Δ[0] ⟶ A)
    (hz : π₀.mk (SSet.yonedaEquiv z) = mapπ₀ ((I).ι ≫ p) c) :
    ∃ i : (part (mapπ₀ ((I).ι ≫ q) c) : SSet.{v}) ⟶ (I : SSet.{v}),
      IsPullback i (stdSimplex.isTerminalObj₀.from _) ((I).ι ≫ p) z ∧
      i ≫ (I).ι ≫ q = (part (mapπ₀ ((I).ι ≫ q) c)).ι := by
  let t := stdSimplex.isTerminalObj₀
  let s := BinaryFan.IsLimit.lift h (t.from B ≫ z) (𝟙 B)
  have sp : s ≫ p = t.from B ≫ z := BinaryFan.IsLimit.lift_fst h _ _
  have sq : s ≫ q = 𝟙 B := BinaryFan.IsLimit.lift_snd h _ _
  have pb : IsPullback s (t.from B) p z := by
    refine IsPullback.mk' sp ?_ ?_
    · intro W a b e _
      simpa only [Category.assoc, sq, Category.comp_id] using congrArg (· ≫ q) e
    · intro W a b e
      refine ⟨a ≫ q, ?_, t.hom_ext _ _⟩
      have hp' : (a ≫ q) ≫ s ≫ p = a ≫ p := by
        rw [sp, ← Category.assoc, t.hom_ext ((a ≫ q) ≫ t.from B) b, e]
      apply BinaryFan.IsLimit.hom_ext h
      · exact (Category.assoc _ _ _).trans hp'
      · change ((a ≫ q) ≫ s) ≫ q = a ≫ q
        rw [Category.assoc, sq, Category.comp_id]
  have sel (x : π₀ B) : x = mapπ₀ ((I).ι ≫ q) c ↔ P (mapπ₀ s x) := by
    have a : mapπ₀ p (mapπ₀ s x) = mapπ₀ ((I).ι ≫ p) c := by
      rw [← mapπ₀_comp_apply, sp, ← hz]
      obtain ⟨v, rfl⟩ := π₀.mk_surjective x
      let u := SSet.yonedaEquiv.symm v
      rw [mapπ₀_mk, ← show SSet.yonedaEquiv u = v from Equiv.apply_symm_apply _ _,
        ← SSet.yonedaEquiv_comp, ← Category.assoc, t.hom_ext (u ≫ t.from B) (𝟙 _),
        Category.id_comp]
    have b : mapπ₀ q (mapπ₀ s x) = x := by rw [← mapπ₀_comp_apply, sq, mapπ₀_id_apply]
    rw [← componentSubcomplex_mem_range_mapπ₀_iff P (mapπ₀ s x)]
    constructor
    · intro e
      refine ⟨c, hπ _ _ ?_ ?_⟩
      · rw [a, mapπ₀_comp_apply]
      · rw [b, e, mapπ₀_comp_apply]
    · rintro ⟨d, hd⟩
      have dc : d = c := hp (by rw [mapπ₀_comp_apply, hd, a])
      rw [← dc, mapπ₀_comp_apply, hd, b]
  have top := (isPullback_componentSubcomplexMap s _ P sel).flip
  have outer := top.paste_vert pb
  rw [t.hom_ext (_ ≫ t.from B) (t.from _)] at outer
  refine ⟨_, outer, ?_⟩
  rw [← Category.assoc, top.w, Category.assoc, sq, Category.comp_id]

end

private theorem prod_ext {A B : SSet.{v}} (x y : π₀ (A ⊗ B))
    (a : mapπ₀ (fst A B) x = mapπ₀ (fst A B) y)
    (b : mapπ₀ (snd A B) x = mapπ₀ (snd A B) y) : x = y :=
  (projections_bijective A B).injective (Prod.ext a b)

/-- The fiber at a specified unit is the full matching counit component. -/
theorem atUnit (c : π₀ (J : SSet.{v})) (z : Δ[0] ⟶ U)
    (hz : π₀.mk (SSet.yonedaEquiv z) = mapπ₀ (unit f g) c) :
    ∃ i : (part (mapπ₀ (counit f g) c) : SSet.{v}) ⟶ (J : SSet.{v}),
      IsPullback i (stdSimplex.isTerminalObj₀.from _) (unit f g) z ∧
      i ≫ counit f g = (part (mapπ₀ (counit f g) c)).ι :=
  slice (fst U V) (snd U V) (tensorProductIsBinaryProduct U V) prod_ext
    (jointAdjunctionComponent f g) (unit_bijective f g).injective c z hz

/-- The fiber at a specified counit is the full matching unit component. -/
theorem atCounit (c : π₀ (J : SSet.{v})) (z : Δ[0] ⟶ V)
    (hz : π₀.mk (SSet.yonedaEquiv z) = mapπ₀ (counit f g) c) :
    ∃ i : (part (mapπ₀ (unit f g) c) : SSet.{v}) ⟶ (J : SSet.{v}),
      IsPullback i (stdSimplex.isTerminalObj₀.from _) (counit f g) z ∧
      i ≫ unit f g = (part (mapπ₀ (unit f g) c)).ι :=
  slice (snd U V) (fst U V) (BinaryFan.isLimitFlip (tensorProductIsBinaryProduct U V))
    (fun x y a b ↦ prod_ext x y b a)
    (jointAdjunctionComponent f g) (counit_bijective f g).injective c z hz

private theorem compare {A B T A' B' T' : SSet.{v}} [B.KanComplex] [B'.KanComplex]
    (p : T ⟶ A) (q : T ⟶ B) (p' : T' ⟶ A') (q' : T' ⟶ B')
    (k : A ⟶ A') (l : B ⟶ B') (r : T ⟶ T')
    (hp : r ≫ p' = p ≫ k) (hq : r ≫ q' = q ≫ l) (hl : HasSimplicialHomotopyInverse l)
    (s : ∀ (c : π₀ T) (z : Δ[0] ⟶ A), π₀.mk (SSet.yonedaEquiv z) = mapπ₀ p c →
      ∃ i : (part (mapπ₀ q c) : SSet.{v}) ⟶ T,
        IsPullback i (stdSimplex.isTerminalObj₀.from _) p z ∧ i ≫ q = (part (mapπ₀ q c)).ι)
    (s' : ∀ (c : π₀ T') (z : Δ[0] ⟶ A'), π₀.mk (SSet.yonedaEquiv z) = mapπ₀ p' c →
      ∃ i : (part (mapπ₀ q' c) : SSet.{v}) ⟶ T',
        IsPullback i (stdSimplex.isTerminalObj₀.from _) p' z ∧ i ≫ q' = (part (mapπ₀ q' c)).ι)
    (c : π₀ T) (z : Δ[0] ⟶ A) (hz : π₀.mk (SSet.yonedaEquiv z) = mapπ₀ p c) :
    let S := part (mapπ₀ q c)
    let S' := part (mapπ₀ q' (mapπ₀ r c))
    ∃ (i : (S : SSet.{v}) ⟶ T) (j : (S' : SSet.{v}) ⟶ T') (m : (S : SSet.{v}) ⟶ (S' : SSet.{v})),
      IsPullback i (stdSimplex.isTerminalObj₀.from _) p z ∧ i ≫ q = S.ι ∧
      IsPullback j (stdSimplex.isTerminalObj₀.from _) p' (z ≫ k) ∧ j ≫ q' = S'.ι ∧
      m ≫ j = i ≫ r ∧ IsPullback S.ι m l S'.ι ∧ HasSimplicialHomotopyInverse m := by
  intro S S'
  obtain ⟨i, hi, ei⟩ := s c z hz
  obtain ⟨j, hj, ej⟩ := s' (mapπ₀ r c) (z ≫ k) (by
    rw [SSet.yonedaEquiv_comp, ← mapπ₀_mk, hz, ← mapπ₀_comp_apply,
      ← mapπ₀_comp_apply, hp])
  let t := stdSimplex.isTerminalObj₀.from (S : SSet.{v})
  have e : (i ≫ r) ≫ p' = t ≫ z ≫ k := by
    rw [Category.assoc, hp, ← Category.assoc, hi.w, Category.assoc]
  let m := hj.lift (i ≫ r) t e
  have em : m ≫ j = i ≫ r := hj.lift_fst _ _ _
  have el : m ≫ S'.ι = S.ι ≫ l := by
    rw [← ej, ← Category.assoc, em, Category.assoc, hq, ← Category.assoc, ei]
  have sel (x : π₀ B) : x = mapπ₀ q c ↔ mapπ₀ l x = mapπ₀ q' (mapπ₀ r c) := by
    rw [← mapπ₀_comp_apply, hq, mapπ₀_comp_apply]
    exact (SimplicialCategoryGenerators.bijective_mapπ₀ hl).injective.eq_iff.symm
  refine ⟨i, j, m, hi, ei, hj, ej, em, ?_⟩
  have hm : m = componentSubcomplexMap l _ _ (fun x ↦ (sel x).mp) := by
    apply (cancel_mono S'.ι).mp
    rw [el, componentSubcomplexMap_ι]
  rw [hm]
  exact ⟨isPullback_componentSubcomplexMap l _ _ sel,
    hasSimplicialHomotopyInverse_componentSubcomplexMap l _ _ sel hl⟩

variable {D : Type w} [Category.{v} D] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D)
  [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)]
  [Quasicategory (sHom (F.obj X) (F.obj X))] [Quasicategory (sHom (F.obj X) (F.obj Y))]
  [Quasicategory (sHom (F.obj Y) (F.obj X))] [Quasicategory (sHom (F.obj Y) (F.obj Y))]
  (hXX : categoricalEquivalences (F.map X X))
  (hXY : categoricalEquivalences (F.map X Y))
  (hYX : categoricalEquivalences (F.map Y X))
  (hYY : categoricalEquivalences (F.map Y Y))

local notation "Ff" => CategoryTheory.Functor.obj (mapHom F X Y) f
local notation "Fg" => CategoryTheory.Functor.obj (mapHom F Y X) g
local notation "um" => eligibleUnitRepresentativesMap F f g hXX hXY hYX hYY
local notation "vm" => eligibleCounitRepresentativesMap F f g hXX hXY hYX hYY
local notation "res" => jointAdjunctionRepresentativesMap f g F hXX hXY hYX hYY
local notation "J'" => jointAdjunctionRepresentatives Ff Fg

/-- On the joint locus both projections commute strictly with comparison. -/
theorem natural :
    res ≫ unit Ff Fg = unit f g ≫ um ∧ res ≫ counit Ff Fg = counit f g ≫ vm := by
  unfold unit counit
  rw [← Category.assoc, ← Category.assoc, jointAdjunctionRepresentativesMap_ι,
    Category.assoc, Category.assoc, tensorHom_fst,
    Category.assoc, Category.assoc, tensorHom_snd]
  exact ⟨rfl, rfl⟩


/-- The induced map at a fixed unit is the restriction of the counit
comparison to the compatible component, and a simplicial homotopy equivalence. -/
theorem compareUnit (c : π₀ (J : SSet.{v})) (z : Δ[0] ⟶ U)
    (hz : π₀.mk (SSet.yonedaEquiv z) = mapπ₀ (unit f g) c) :
    let S := part (mapπ₀ (counit f g) c)
    let S' := part (mapπ₀ (counit Ff Fg) (mapπ₀ res c))
    ∃ (i : (S : SSet.{v}) ⟶ (J : SSet.{v})) (j : (S' : SSet.{v}) ⟶ (J' : SSet.{v}))
      (m : (S : SSet.{v}) ⟶ (S' : SSet.{v})),
      IsPullback i (stdSimplex.isTerminalObj₀.from _) (unit f g) z ∧
      i ≫ counit f g = S.ι ∧
      IsPullback j (stdSimplex.isTerminalObj₀.from _) (unit Ff Fg) (z ≫ um) ∧
      j ≫ counit Ff Fg = S'.ι ∧ m ≫ j = i ≫ res ∧
      IsPullback S.ι m vm S'.ι ∧ HasSimplicialHomotopyInverse m := by
  have : (V).KanComplex := eligibleCounitRepresentatives_kanComplex f g
  have : KanComplex (eligibleCounitRepresentatives Ff Fg : SSet.{v}) :=
    eligibleCounitRepresentatives_kanComplex Ff Fg
  obtain ⟨pu, pv⟩ := natural f g F hXX hXY hYX hYY
  exact compare (unit f g) (counit f g) (unit Ff Fg) (counit Ff Fg)
    um vm res pu pv
    (hasSimplicialHomotopyInverse_eligibleCounitRepresentativesMap F f g hXX hXY hYX hYY)
    (fun x y e ↦ atUnit f g x y e) (fun x y e ↦ atUnit Ff Fg x y e) c z hz

/-- The induced map at a fixed counit is the restriction of the unit
comparison to the compatible component, and a simplicial homotopy equivalence. -/
theorem compareCounit (c : π₀ (J : SSet.{v})) (z : Δ[0] ⟶ V)
    (hz : π₀.mk (SSet.yonedaEquiv z) = mapπ₀ (counit f g) c) :
    let S := part (mapπ₀ (unit f g) c)
    let S' := part (mapπ₀ (unit Ff Fg) (mapπ₀ res c))
    ∃ (i : (S : SSet.{v}) ⟶ (J : SSet.{v})) (j : (S' : SSet.{v}) ⟶ (J' : SSet.{v}))
      (m : (S : SSet.{v}) ⟶ (S' : SSet.{v})),
      IsPullback i (stdSimplex.isTerminalObj₀.from _) (counit f g) z ∧
      i ≫ unit f g = S.ι ∧
      IsPullback j (stdSimplex.isTerminalObj₀.from _) (counit Ff Fg) (z ≫ vm) ∧
      j ≫ unit Ff Fg = S'.ι ∧ m ≫ j = i ≫ res ∧
      IsPullback S.ι m um S'.ι ∧ HasSimplicialHomotopyInverse m := by
  have : (U).KanComplex := eligibleUnitRepresentatives_kanComplex f g
  have : KanComplex (eligibleUnitRepresentatives Ff Fg : SSet.{v}) :=
    eligibleUnitRepresentatives_kanComplex Ff Fg
  obtain ⟨pu, pv⟩ := natural f g F hXX hXY hYX hYY
  exact compare (counit f g) (unit f g) (counit Ff Fg) (unit Ff Fg)
    vm um res pv pu
    (hasSimplicialHomotopyInverse_eligibleUnitRepresentativesMap F f g hXX hXY hYX hYY)
    (fun x y e ↦ atCounit f g x y e) (fun x y e ↦ atCounit Ff Fg x y e) c z hz

end

end LeanFormalizations.InfinityCosmos.JointProjectionFibers
