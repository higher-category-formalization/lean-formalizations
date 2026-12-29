module

public import LeanFormalizations.Quasicategories.RightMappingComparison
public import LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.KanQuillenCriterion
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import Mathlib.CategoryTheory.Adhesive.Basic

/-!
# Testing a strict composition relation in a locally Kan simplicial category

The walking hom tests in the [proof of HTT A.3.2.26](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap0-appendix.tex#L3430-L3491)
allow a single forward hom to vary. Here the source requires its composites with two
parallel arrows to agree. A map on `01` determines a labelled functor precisely if it
equalizes the two postcompositions. Doubling the Kan replacement of `K` along `K` and
then embedding the double in a Kan complex realizes that solution locus as `K`, strictly.

For the horn inclusion in dimension at least two, an unrestricted leading-hom filler
exists but no enriched functor extends the prescribed tester. The parameter varies in
the source `tester P`. Identifying a fibre inside an object-function-only mapping space
requires a separate comparison; nonfibrancy of a subobject alone would not suffice.
-/

public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.EnrichedRelationTester

open SSet RightMappingComparison
attribute [local instance] enrichedFunctorCategory
noncomputable section

/-- Three ordered objects with a single possibly nonidentity two-step composition. -/
inductive Place : Type u where
  | left | mid | right

/-- A discrete pair of labels, with no paths between them. -/
abbrev labels := (SimplicialObject.const (Type u)).obj (ULift.{u} Bool)
private abbrev empty := (SimplicialObject.const (Type u)).obj PEmpty.{u+1}

/-- The forward homs are `X`, two labels, and `Y`. -/
@[expose] def hom (X Y : SSet.{u}) : Place.{u} → Place.{u} → SSet.{u}
  | .left, .left | .mid, .mid | .right, .right => 𝟙_ SSet.{u}
  | .left, .mid => X
  | .mid, .right => labels
  | .left, .right => Y
  | .mid, .left | .right, .left | .right, .mid => (SimplicialObject.const (Type u)).obj PEmpty.{u+1}

/-- The map branching on the chosen label. -/
@[expose] def select {X Y : SSet.{u}} (f g : X ⟶ Y) : X ⊗ labels ⟶ Y where
  app d := TypeCat.ofHom fun p ↦ if p.2.down then g.app d p.1 else f.app d p.1
  naturality n m i := by
    apply ConcreteCategory.hom_ext
    rintro ⟨x, ⟨b | b⟩⟩
    · exact f.naturality_apply i x
    · exact g.naturality_apply i x

private theorem empty_elim {n : SimplexCategoryᵒᵖ} (a : empty.{u}.obj n) : False := nomatch a

private def emptyLeft (X Y : SSet.{u}) : empty ⊗ X ⟶ Y where
  app _ := TypeCat.ofHom fun x ↦ nomatch x.1
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro x; exact (empty_elim x.1).elim

private def emptyRight (X Y : SSet.{u}) : X ⊗ empty ⟶ Y where
  app _ := TypeCat.ofHom fun x ↦ nomatch x.2
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro x; exact (empty_elim x.2).elim

/-- Identity factors are discarded; the nontrivial two-step composition selects the labelled map. -/
def composition {X Y : SSet.{u}} (f g : X ⟶ Y) :
    ∀ a b c : Place.{u}, hom X Y a b ⊗ hom X Y b c ⟶ hom X Y a c
  | .left, .left, _ | .mid, .mid, _ | .right, .right, _ => snd _ _
  | _, .left, .left | _, .mid, .mid | _, .right, .right => fst _ _
  | .left, .mid, .right => select f g
  | .mid, .left, _ | .right, .left, _ | .right, .mid, _ => emptyLeft _ _
  | _, .mid, .left | _, .right, .mid | _, .right, .left => emptyRight _ _

/-- The simplicial enrichment with this composition law. -/
@[expose, instance_reducible] def enrichment {X Y : SSet.{u}} (f g : X ⟶ Y) :
    EnrichedCategory SSet.{u} Place.{u} where
  Hom := hom X Y
  id
    | .left | .mid | .right => 𝟙 _
  comp := composition f g
  id_comp := by
    rintro (a | a | a) (b | b | b) <;> rfl
  comp_id := by
    rintro (a | a | a) (b | b | b) <;> rfl
  assoc := by
    rintro (a | a | a) (b | b | b) (c | c | c) (d | d | d)
    all_goals apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨r,s,t⟩
    all_goals first
      | rfl
      | exact (empty_elim r).elim
      | exact (empty_elim s).elim
      | exact (empty_elim t).elim

/-- The small simplicial category of this pair. No enrichment instance is installed
on the bare type of object labels. -/
@[expose] def diagram {X Y : SSet.{u}} (f g : X ⟶ Y) : SCat.{u} :=
  @EnrichedCat.of SSet.{u} _ _ Place.{u} (enrichment f g)

/-- In the relation tester the two composites of every arrow in `P` are equal. -/
abbrev tester (P : SSet.{u}) := diagram (𝟙 P) (𝟙 P)

variable {X Y X' Y' P Q : SSet.{u}}

/-- Map all three forward homs. The square is exactly preservation of two-step composition. -/
@[expose] def changeWithLabels {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} (s : X ⟶ X') (t : Y ⟶ Y')
    (l : labels.{u} ⟶ labels.{u}) (w : select f g ≫ t = (s ⊗ₘ l) ≫ select f' g') :
    diagram f g ⟶ diagram f' g' where
  obj a := a
  map
    | .left, .mid => s
    | .left, .right => t
    | .mid, .right => l
    | .left, .left | .mid, .mid | .right, .right
    | .mid, .left | .right, .mid | .right, .left => 𝟙 _
  map_id := by rintro (a | a | a) <;> rfl
  map_comp := by
    rintro (a | a | a) (b | b | b) (c | c | c)
    all_goals apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x,k⟩
    all_goals first
      | rfl
      | exact (empty_elim k).elim
      | exact (empty_elim x).elim
      | exact ConcreteCategory.congr_hom (congr_app w n) (show (X ⊗ labels).obj n from (x, k))

/-- A commuting map of pairs preserves both individual labels. -/
@[expose] def change {f g : X ⟶ Y} {f' g' : X' ⟶ Y'} (s : X ⟶ X') (t : Y ⟶ Y')
    (hf : f ≫ t = s ≫ f') (hg : g ≫ t = s ≫ g') : diagram f g ⟶ diagram f' g' :=
  changeWithLabels s t (𝟙 _) (by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x, ⟨b | b⟩⟩
    · exact ConcreteCategory.congr_hom (congr_app hf n) x
    · exact ConcreteCategory.congr_hom (congr_app hg n) x)

/-- Collapsing both arrows onto the first label allows an arbitrary leading map. The
resulting functor does not satisfy the marking condition on the parallel-arrow hom. -/
@[expose] def collapse (f g : X ⟶ Y) (s : P ⟶ X) : tester P ⟶ diagram f g :=
  changeWithLabels s (s ≫ f) (SSet.const (Y := labels) (ULift.up false)) (by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x, ⟨b | b⟩⟩ <;> rfl)

/-- Parameter change sends both copies of `P` along the original simplicial map. -/
@[expose] def parameter (i : P ⟶ Q) : tester P ⟶ tester Q := change i i (by simp) (by simp)

/-- Composition with the first named arrow is exactly `f`. -/
theorem post_false (f g : X ⟶ Y) :
    lift (𝟙 X) (SSet.const (Y := labels) (ULift.up false)) ≫
      eComp SSet (C := diagram f g) .left .mid .right = f := by rfl

/-- Composition with the second named arrow is exactly `g`. -/
theorem post_true (f g : X ⟶ Y) :
    lift (𝟙 X) (SSet.const (Y := labels) (ULift.up true)) ≫
      eComp SSet (C := diagram f g) .left .mid .right = g := by rfl

private theorem constKan (U : Type u) : SSet.KanComplex ((SimplicialObject.const (Type u)).obj U) := by
  let ht : IsTerminal (C := SSet.{u}) ((Functor.const _).obj PUnit) :=
    Functor.isTerminalConst _ Types.isTerminalPUnit
  exact (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (ht.from _) ht).2 (fibration_of_const _)

/-- Every hom is Kan when the two variable homs are Kan, including backwards homs. -/
theorem locallyKan (f g : X ⟶ Y) [X.KanComplex] [Y.KanComplex] :
    ∀ a b : diagram f g, (a ⟶[SSet] b).KanComplex := by
  change ∀ a b : Place.{u}, SSet.KanComplex (hom X Y a b)
  rintro (a | a | a) (b | b | b)
  · exact constKan PUnit
  · exact inferInstanceAs X.KanComplex
  · exact inferInstanceAs Y.KanComplex
  · exact constKan PEmpty
  · exact constKan PUnit
  · exact constKan (ULift.{u} Bool)
  · exact constKan PEmpty
  · exact constKan PEmpty
  · exact constKan PUnit

/-- An actual enriched functor with strict identity object action and the identity on
`12`. Transport along the object equality identifies its `12`-map with an endomap. -/
@[expose] def Keeps {f g : X ⟶ Y} (F : tester P ⟶ diagram f g) : Prop :=
  ∃ h : F.obj = id, homMap F (congrFun h Place.mid) (congrFun h Place.right) = 𝟙 labels

/-- The two arrow labels are part of this strict fibre, in addition to the object labels. -/
abbrev Labelled (P : SSet.{u}) (f g : X ⟶ Y) := {F : tester P ⟶ diagram f g // Keeps F}

variable (f g : X ⟶ Y)

/-- Realize one equalizing map as a functor; on `02` use its original composite. -/
@[expose] def realize (s : {s : P ⟶ X // s ≫ f = s ≫ g}) : Labelled P f g :=
  ⟨change s.val (s.val ≫ f) (Category.id_comp _) ((Category.id_comp _).trans s.property),
    rfl, Category.comp_id _⟩

/-- Read the original `01` map (with the image objects transported to their labels). -/
def leading (F : Labelled P f g) : P ⟶ X :=
  homMap F.val (congrFun F.property.choose Place.left) (congrFun F.property.choose Place.mid)

/-- Read the `02` map, which for a labelled functor must be the common composite. -/
def long (F : Labelled P f g) : P ⟶ Y :=
  homMap F.val (congrFun F.property.choose Place.left) (congrFun F.property.choose Place.right)

@[simp] theorem realize_leading (s : {s : P ⟶ X // s ≫ f = s ≫ g}) :
    leading f g (realize f g s) = s.val := Category.comp_id _

@[simp] theorem realize_long (s : {s : P ⟶ X // s ≫ f = s ≫ g}) :
    long f g (realize f g s) = s.val ≫ f := Category.comp_id _

/-- The two composition equations of the source force the equality on every simplex. -/
theorem long_eq (F : Labelled P f g) :
    long f g F = leading f g F ≫ f ∧ long f g F = leading f g F ≫ g := by
  obtain ⟨⟨ob, m, hi, hc⟩, ⟨h, hm⟩⟩ := F
  change ob = id at h
  subst ob
  have h12 : m .mid .right = 𝟙 labels := (Category.comp_id _).symm.trans hm
  suffices m .left .right = m .left .mid ≫ f ∧ m .left .right = m .left .mid ≫ g by
    simp only [long, leading, homMap, eqToHom_refl, Category.comp_id]
    exact this
  constructor
  all_goals apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a
  · have e := ConcreteCategory.congr_hom (congr_app (hc .left .mid .right) d)
      (show (P ⊗ labels).obj d from (a, ⟨false⟩))
    rw [h12] at e
    exact e
  · have e := ConcreteCategory.congr_hom (congr_app (hc .left .mid .right) d)
      (show (P ⊗ labels).obj d from (a, ⟨true⟩))
    rw [h12] at e
    exact e

private theorem eta (F : Labelled P f g) :
    realize f g ⟨leading f g F, (long_eq f g F).1.symm.trans (long_eq f g F).2⟩ = F := by
  have e := (long_eq f g F).1
  obtain ⟨⟨ob, m, hi, hc⟩, ⟨h, hm⟩⟩ := F
  change ob = id at h
  subst ob
  have h12 : m .mid .right = 𝟙 labels := (Category.comp_id _).symm.trans hm
  apply Subtype.ext
  refine EnrichedFunctor.ext SSet ?_ ?_
  · intro; rfl
  rintro (a | a | a) (b | b | b)
  all_goals first
    | exact toUnit_unique _ _
    | exact (Category.comp_id _).trans h12.symm
    | exact (Category.comp_id _).trans (Category.comp_id _)
    | exact (Category.comp_id _).trans (e.symm.trans (Category.comp_id _))
    | apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro t; exact (empty_elim t).elim

/-- Equalizing maps classify exactly the strictly labelled enriched functors. -/
def solutionEquiv (P : SSet.{u}) : {s : P ⟶ X // s ≫ f = s ≫ g} ≃ Labelled P f g where
  toFun := realize f g
  invFun F := ⟨leading f g F, (long_eq f g F).1.symm.trans (long_eq f g F).2⟩
  left_inv _ := Subtype.ext (realize_leading ..)
  right_inv := eta f g

@[simp] theorem solutionEquiv_apply (s : {s : P ⟶ X // s ≫ f = s ≫ g}) :
    solutionEquiv f g P s = realize f g s := by rfl

/-- Restriction of the classified functor acts by precomposition on the equalizing map. -/
theorem solutionEquiv_pre (i : P ⟶ Q) (s : {s : Q ⟶ X // s ≫ f = s ≫ g}) :
    parameter i ≫ (solutionEquiv f g Q s).val = (solutionEquiv f g P
      ⟨i ≫ s.val, by rw [Category.assoc, Category.assoc, s.property]⟩).val := by
  refine EnrichedFunctor.ext SSet ?_ ?_
  · intro; rfl
  rintro (a | a | a) (b | b | b) <;> rfl

variable {f g} in
/-- The restriction already detects whether the object and arrow labels are preserved. -/
theorem keeps_of_restriction (i : P ⟶ Q) {F : tester Q ⟶ diagram f g}
    (hk : Keeps (parameter i ≫ F)) : Keeps F := by
  obtain ⟨h, h12⟩ := hk
  refine ⟨h, ?_⟩
  exact (congrArg (· ≫ eqToHom _) (Category.id_comp (F.map .mid .right))).symm.trans h12

section Realization

/-- Embed the prescribed locus in a Kan complex. -/
abbrev ambient (K : SSet.{u}) := kanReplacement.obj K

/-- The original map to the ambient Kan complex. -/
abbrev inclusion (K : SSet.{u}) : K ⟶ ambient K := kanReplacementUnit.app K

/-- Fibrant replacement retains the strict locus by a monomorphism. -/
theorem inclusion_mono (K : SSet.{u}) : Mono (inclusion K) :=
  ((anodyneExtensions_iff_mono_and_isIso_toKanHomotopyCategory_map _).1
    (anodyneExtensions_kanReplacementUnit K)).1

/-- Glue two copies along precisely the given simplicial set before taking a Kan replacement. -/
abbrev double (K : SSet.{u}) := pushout (inclusion K) (inclusion K)

/-- The two maps to a Kan target which agree precisely on the chosen locus. -/
abbrev leftMap (K : SSet.{u}) := pushout.inl (inclusion K) (inclusion K) ≫ inclusion (double K)

/-- The second inclusion into the same replaced double. -/
abbrev rightMap (K : SSet.{u}) := pushout.inr (inclusion K) (inclusion K) ≫ inclusion (double K)

/-- The fork whose leg is the original Kan replacement embedding of `K`. -/
@[expose] def locusFork (K : SSet.{u}) : Fork (leftMap K) (rightMap K) :=
  Fork.ofι (inclusion K) (by simp only [leftMap, rightMap, pushout.condition_assoc])

/-- The original embedding *is* the strict equalizer. Cancel the mono into the second
Kan replacement, then use the pullback square defining the double. No limit-preservation
property of Kan replacement is used. -/
def locusLimit (K : SSet.{u}) : IsLimit (locusFork K) := by
  let := inclusion_mono K
  let := inclusion_mono (double K)
  let sq := Adhesive.isPullback_of_isPushout_of_mono_left
    (IsPushout.of_hasPushout (inclusion K) (inclusion K))
  refine Fork.IsLimit.mk' _ fun s ↦ ?_
  have h : s.ι ≫ pushout.inl (inclusion K) (inclusion K) = s.ι ≫ pushout.inr _ _ :=
    (cancel_mono (inclusion (double K))).1 (by simpa only [Category.assoc] using s.condition)
  refine ⟨sq.lift s.ι s.ι h, sq.lift_fst .., fun {m} hm ↦ ?_⟩
  exact (cancel_mono (inclusion K)).1 (hm.trans (sq.lift_fst ..).symm)

/-- Factor an equalizing map uniquely through the original `K`, naturally in the test space. -/
def equalizingEquiv (K P : SSet.{u}) : (P ⟶ K) ≃
    {s : P ⟶ ambient K // s ≫ leftMap K = s ≫ rightMap K} := Fork.IsLimit.homIso (locusLimit K) P

@[simp] theorem equalizingEquiv_val (K : SSet.{u}) (s : P ⟶ K) :
    (equalizingEquiv K P s).val = s ≫ inclusion K := by rfl

/-- A locally Kan three-object target realizing the specified solution space. -/
abbrev target (K : SSet.{u}) := diagram (leftMap K) (rightMap K)

theorem target_locallyKan (K : SSet.{u}) : ∀ x y : target K, (x ⟶[SSet] y).KanComplex := by
  let := kanComplex_kanReplacement K
  let := kanComplex_kanReplacement (double K)
  exact locallyKan (leftMap K) (rightMap K)

/-- For this target the strictly labelled functors out of the tester are represented by
`K` itself, without any fibrancy assumption on `K`. -/
def classify (K P : SSet.{u}) : (P ⟶ K) ≃ Labelled P (leftMap K) (rightMap K) :=
  (equalizingEquiv K P).trans (solutionEquiv _ _ P)

@[simp] theorem classify_leading (K : SSet.{u}) (s : P ⟶ K) :
    leading _ _ (classify K P s) = s ≫ inclusion K := realize_leading ..

@[simp] theorem classify_long (K : SSet.{u}) (s : P ⟶ K) :
    long _ _ (classify K P s) = (s ≫ inclusion K) ≫ leftMap K := realize_long ..

/-- Naturality is equality of strict enriched functors, including the whole long hom. -/
theorem classify_pre (K : SSet.{u}) (i : P ⟶ Q) (s : Q ⟶ K) :
    parameter i ≫ (classify K Q s).val = (classify K P (i ≫ s)).val := by
  exact (solutionEquiv_pre _ _ i (equalizingEquiv K Q s)).trans
    (congrArg (fun a ↦ (solutionEquiv (leftMap K) (rightMap K) P a).val)
      (Subtype.ext (Category.assoc ..).symm))

/-- No marking condition on the potential extension: the restriction already fixes
its objects and its entire two-arrow hom map. -/
theorem extension_iff (K : SSet.{u}) (i : P ⟶ Q) (s : P ⟶ K) :
    (∃ G : tester Q ⟶ target K, parameter i ≫ G = (classify K P s).val) ↔
      ∃ t : Q ⟶ K, i ≫ t = s := by
  constructor
  · rintro ⟨G, he⟩
    let F : Labelled Q (leftMap K) (rightMap K) :=
      ⟨G, keeps_of_restriction i (he ▸ (classify K P s).property)⟩
    let t := (classify K Q).symm F
    have h : (classify K Q t).val = G := congrArg Subtype.val ((classify K Q).apply_symm_apply F)
    refine ⟨t, (classify K P).injective (Subtype.ext ?_)⟩
    exact (classify_pre K i t).symm.trans ((congrArg (parameter i ≫ ·) h).trans he)
  · rintro ⟨t, rfl⟩
    exact ⟨(classify K Q t).val, classify_pre K i t⟩

/-- A retraction would induce an endomorphism of the standard simplex fixing every
vertex. The ordinal endomorphism is then the identity, but the top simplex does not
belong to the horn. This applies to both outer and inner horns in dimension at least two;
compare the degree-two inner-horn regression in `ExInfinityFibrantTests`. -/
theorem horn_no_retraction (n : ℕ) (k : Fin (n + 3)) :
    ¬ ∃ r : (Δ[n + 2] : SSet.{u}) ⟶ Λ[n + 2, k], Λ[n + 2, k].ι ≫ r = 𝟙 _ := by
  rintro ⟨r, hr⟩
  let K := horn.{u} (n + 2) k
  let b := stdSimplex.fullyFaithful.preimage (r ≫ K.ι)
  have hb : stdSimplex.map b = r ≫ K.ι := stdSimplex.fullyFaithful.map_preimage _
  have fix : K.ι ≫ stdSimplex.map b = K.ι := by rw [hb, ← Category.assoc, hr, Category.id_comp]
  have h : b = 𝟙 ⦋n + 2⦌ := by
    apply SimplexCategory.homEquivOrderHom.injective
    apply DFunLike.ext
    intro j
    let x : (Δ[n + 2] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm j
    have hx : x ∈ K.obj (op ⦋0⦌) := by dsimp only [K]; rw [horn_obj_zero]; trivial
    exact congrArg stdSimplex.obj₀Equiv
      (ConcreteCategory.congr_hom (congr_app fix (op ⦋0⦌)) (show K.toFunctor _⦋0⦌ from ⟨x, hx⟩))
  have e : r ≫ K.ι = 𝟙 _ := hb.symm.trans ((congrArg stdSimplex.map h).trans (stdSimplex.map_id _))
  let z : (Δ[n + 2] : SSet.{u}) _⦋n + 2⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋n + 2⦌)
  have hz : (r ≫ K.ι).app (op ⦋n + 2⦌) z ∈ K.obj (op ⦋n + 2⦌) := (r.app _ z).property
  rw [e] at hz
  exact objEquiv_symm_notMem_horn_of_isIso k (𝟙 ⦋n + 2⦌) hz

/-- In a locally Kan target the first hom fills the identity horn. None of those
fillers equalizes the two postcomposites, and no enriched extension (marked or not)
exists along the corresponding parameter map. -/
theorem horn_obstruction (n : ℕ) (k : Fin (n + 3)) :
    let K := horn.{u} (n + 2) k
    (∀ x y : target K, (x ⟶[SSet] y).KanComplex) ∧
    (∃ t : Δ[n + 2] ⟶ ambient K, K.ι ≫ t = inclusion K) ∧
    (∀ t : Δ[n + 2] ⟶ ambient K, K.ι ≫ t = inclusion K → t ≫ leftMap K ≠ t ≫ rightMap K) ∧
    ¬ ∃ G : tester (Δ[n + 2] : SSet.{u}) ⟶ target K,
        parameter K.ι ≫ G = (classify K K (𝟙 K.toSSet)).val := by
  intro K
  let := kanComplex_kanReplacement K.toFunctor
  refine ⟨target_locallyKan _, ?_, ?_, fun he ↦ horn_no_retraction n k ((extension_iff _ _ _).1 he)⟩
  · obtain ⟨t, ht⟩ := @KanComplex.hornFilling (ambient K.toSSet) _ (n + 1) k (inclusion K)
    exact ⟨t, ht.symm⟩
  · intro t ht w
    let := inclusion_mono K.toFunctor
    let a := (equalizingEquiv K _).symm ⟨t, w⟩
    have ha : a ≫ inclusion K = t := (equalizingEquiv_val K a).symm.trans
      (congrArg Subtype.val ((equalizingEquiv K _).apply_symm_apply ⟨t, w⟩))
    apply horn_no_retraction n k
    refine ⟨a, (cancel_mono (inclusion K)).1 ?_⟩
    rw [Category.assoc, ha, ht, Category.id_comp]

end Realization

end
end LeanFormalizations.Quasicategories.EnrichedRelationTester
