module

public import LeanFormalizations.Quasicategories.SimplicialCategoryGeneratingLifts

/-!
# Diagrams of enriched Homs with compatible object labels

In the proof of [HTT A.3.2.27](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=887),
walking arrows turn a lifting problem on a diagram of mapping objects into one
on a diagram of enriched categories. Both endpoints, and the whole natural
transformation on the forward Homs, are prescribed.
-/

@[expose] public section

open CategoryTheory Limits EnrichedCategory SSet Functor

universe u v w

namespace LeanFormalizations.Quasicategories.EnrichedHomDiagrams

open RightMappingComparison SimplicialWalkingArrow SimplicialCategoryGenerators
attribute [local instance] enrichedFunctorCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {J : Type w} [Category.{v} J] {D : J ⥤ SCat.{u}}

/-- A compatible choice of an actual object at every index. -/
structure Label (D : J ⥤ SCat.{u}) where
  obj (j : J) : D.obj j
  naturality {j k : J} (f : j ⟶ k) : (D.map f).obj (obj j) = obj k

/-- Transporting the endpoints of the identity functor still gives the identity on Homs. -/
theorem map_identity {C : SCat.{u}} {F : C ⟶ C} (h : F = 𝟙 C) {a b : C}
    (ha : F.obj a = a) (hb : F.obj b = b) : homMap F ha hb = 𝟙 _ := by
  subst F; exact Category.comp_id _

/-- Both endpoints of a transition Hom are transported along the given label equations. -/
def homDiagram (x y : Label D) : J ⥤ SSet.{u} where
  obj j := x.obj j ⟶[SSet] y.obj j
  map f := homMap (D.map f) (x.naturality f) (y.naturality f)
  map_id j := map_identity (D.map_id j) _ _
  map_comp f g := (homMap_comp (F := D.map f) (G := D.map g) (H := D.map (f ≫ g))
    (D.map_comp f g).symm (x.naturality f) (y.naturality f) (x.naturality g) (y.naturality g)
    (x.naturality _) (y.naturality _)).symm

/-- A natural diagram of walking-arrow functors which take both specified values. -/
abbrev Family (x y : Label D) (K : J ⥤ SSet.{u}) :=
  { t : K ⋙ walkingSimplicialArrow ⟶ D // ∀ j,
    (t.app j).obj .source = x.obj j ∧ (t.app j).obj .target = y.obj j }

/-- A single walking arrow with its two prescribed object images. -/
abbrev marked {K : SSet.{u}} {C : SCat.{u}} (x y : C) :=
  MarkedEnrichedFunctor (A := asSCat K) .source .target x y

/-- Postcompose a marked arrow, transporting its two specified labels. -/
def post {K : SSet.{u}} {C E : SCat.{u}} {a b : C} {a' b' : E}
    (m : marked (K := K) a b) (F : C ⟶ E) (ha : F.obj a = a') (hb : F.obj b = b') :
    marked (K := K) a' b' :=
  ⟨m.val.comp SSet F, (congrArg F.obj m.property.1).trans ha, (congrArg F.obj m.property.2).trans hb⟩

/-- On the forward Hom, postcomposition is the given transported Hom map. -/
theorem read_post {K : SSet.{u}} {C E : SCat.{u}} {a b : C} {a' b' : E}
    (m : marked (K := K) a b) (F : C ⟶ E) (ha : F.obj a = a') (hb : F.obj b = b') :
    markedFunctorEquiv K _ _ (post m F ha hb) = markedFunctorEquiv K _ _ m ≫ homMap F ha hb :=
  (homMap_comp (F := m.val) (G := F) (H := m.val.comp SSet F) rfl m.property.1 m.property.2 ha hb
    (post m F ha hb).property.1 (post m F ha hb).property.2).symm

/-- Restriction on the parameter fixes both endpoint labels. -/
def pre {K L : SSet.{u}} {C : SCat.{u}} {a b : C} (f : K ⟶ L)
    (m : marked (K := L) a b) : marked (K := K) a b := ⟨walkingSimplicialArrow.map f ≫ m.val, m.property⟩

/-- Read the forward Hom after restricting the walking parameter. -/
theorem read_pre {K L : SSet.{u}} {C : SCat.{u}} {a b : C} (f : K ⟶ L)
    (m : marked (K := L) a b) : markedFunctorEquiv K _ _ (pre f m) = f ≫ markedFunctorEquiv L _ _ m :=
  markedFunctorEquiv_precomp f a b m

variable {x y : Label D} {K L : J ⥤ SSet.{u}}

/-- Read off the original forward Hom at every index. -/
def read (t : Family x y K) : K ⟶ homDiagram x y where
  app j := homMap (t.val.app j) (t.property j).1 (t.property j).2
  naturality j k f := by
    let a : marked (K := K.obj j) (x.obj j) (y.obj j) := ⟨_, t.property j⟩
    let b : marked (K := K.obj k) (x.obj k) (y.obj k) := ⟨_, t.property k⟩
    have e : pre (K.map f) b = post a (D.map f) (x.naturality f) (y.naturality f) :=
      Subtype.ext (t.val.naturality f)
    exact (read_pre _ b).symm.trans ((congrArg (markedFunctorEquiv _ _ _) e).trans (read_post ..))

/-- Assemble a natural family from the maps on Homs; the commuting squares
are checked on the varying forward Hom with the prescribed two endpoints. -/
def assemble (t : K ⟶ homDiagram x y) : Family x y K := by
  let m j := (markedFunctorEquiv (K.obj j) (x.obj j) (y.obj j)).symm (t.app j)
  refine ⟨⟨fun j ↦ (m j).val, fun j k f ↦ ?_⟩, fun j ↦ (m j).property⟩
  apply congrArg Subtype.val (show pre (K.map f) (m k) = post (m j) (D.map f) (x.naturality f) (y.naturality f) from ?_)
  apply (markedFunctorEquiv _ _ _).injective
  rw [read_pre, read_post, show markedFunctorEquiv _ _ _ (m k) = _ from Equiv.apply_symm_apply _ (t.app k),
    show markedFunctorEquiv _ _ _ (m j) = _ from Equiv.apply_symm_apply _ (t.app j)]
  exact t.naturality f

/-- The walking-arrow classifier for the whole diagram, not just a product of stagewise classifiers. -/
def familyEquiv (x y : Label D) (K : J ⥤ SSet.{u}) : Family x y K ≃ (K ⟶ homDiagram x y) where
  toFun := read
  invFun := assemble
  left_inv t := by
    apply Subtype.ext; apply NatTrans.ext; funext j
    let m : marked (K := K.obj j) (x.obj j) (y.obj j) := ⟨_, t.property j⟩
    exact congrArg Subtype.val ((markedFunctorEquiv _ _ _).symm_apply_apply m)
  right_inv t := by
    apply NatTrans.ext; funext j
    exact (markedFunctorEquiv _ _ _).apply_symm_apply (t.app j)

/-- Restrict the original family along the given parameter transformation. -/
def restrict (i : K ⟶ L) (t : Family x y L) : Family x y K :=
  ⟨whiskerRight i walkingSimplicialArrow ≫ t.val, t.property⟩

@[simp] theorem read_restrict (i : K ⟶ L) (t : Family x y L) :
    read (restrict i t) = i ≫ read t := by
  apply NatTrans.ext; funext j
  exact read_pre (i.app j) (show marked (K := L.obj j) (x.obj j) (y.obj j) from ⟨_, t.property j⟩)

/-- Lifts with the prescribed top transformation correspond in both directions. -/
theorem extends_iff (i : K ⟶ L) (t : Family x y K) :
    (∃ s : Family x y L, restrict i s = t) ↔ ∃ b : L ⟶ homDiagram x y, i ≫ b = read t := by
  refine ⟨?_, ?_⟩
  · rintro ⟨s, rfl⟩; exact ⟨read s, (read_restrict i s).symm⟩
  · rintro ⟨b, hb⟩
    refine ⟨assemble b, (familyEquiv x y K).injective ?_⟩
    change read (restrict i (assemble b)) = read t
    rw [read_restrict, show read (assemble b) = b from (familyEquiv x y L).apply_symm_apply b, hb]

/-- An unrestricted extension on walking diagrams automatically preserves the two
fixed endpoints, since the walking transformation is the identity on their labels. -/
theorem hom_extension (i : K ⟶ L)
    (lift : ∀ t : K ⋙ walkingSimplicialArrow ⟶ D,
      ∃ s : L ⋙ walkingSimplicialArrow ⟶ D, whiskerRight i walkingSimplicialArrow ≫ s = t)
    (a : K ⟶ homDiagram x y) : ∃ b : L ⟶ homDiagram x y, i ≫ b = a := by
  let t := assemble a
  obtain ⟨s, hs⟩ := lift t.val
  have h (j : J) := NatTrans.congr_app hs j
  have ends (j : J) : (s.app j).obj .source = x.obj j ∧ (s.app j).obj .target = y.obj j :=
    ⟨(congrArg (fun F : asSCat (K.obj j) ⟶ D.obj j ↦ F.obj .source) (h j)).trans (t.property j).1,
     (congrArg (fun F : asSCat (K.obj j) ⟶ D.obj j ↦ F.obj .target) (h j)).trans (t.property j).2⟩
  obtain ⟨b, hb⟩ := (extends_iff i t).1 ⟨⟨s, ends⟩, Subtype.ext hs⟩
  exact ⟨b, hb.trans ((familyEquiv x y K).apply_symm_apply a)⟩

/-- The endpoints of an unrestricted natural walking family are themselves compatible. -/
def sourceLabel (t : K ⋙ walkingSimplicialArrow ⟶ D) : Label D where
  obj j := (t.app j).obj .source
  naturality {j k} f := (congrArg (fun F : asSCat (K.obj j) ⟶ D.obj k ↦ F.obj .source) (t.naturality f)).symm

/-- The compatible target objects of a natural walking family. -/
def targetLabel (t : K ⋙ walkingSimplicialArrow ⟶ D) : Label D where
  obj j := (t.app j).obj .target
  naturality {j k} f := (congrArg (fun F : asSCat (K.obj j) ⟶ D.obj k ↦ F.obj .target) (t.naturality f)).symm

/-- Without an assumed model on simplicial categories, the two actual extension tests
already agree, for each parameter transformation. -/
theorem walking_extensions_iff (D : J ⥤ SCat.{u}) (i : K ⟶ L) :
    (∀ t : K ⋙ walkingSimplicialArrow ⟶ D, ∃ s : L ⋙ walkingSimplicialArrow ⟶ D,
      whiskerRight i walkingSimplicialArrow ≫ s = t) ↔ ∀ (x y : Label D) (a : K ⟶ homDiagram x y),
        ∃ b : L ⟶ homDiagram x y, i ≫ b = a := by
  refine ⟨fun h _ _ a ↦ hom_extension i h a, ?_⟩
  intro h t
  let a : Family (sourceLabel t) (targetLabel t) K := ⟨t, fun _ ↦ ⟨rfl, rfl⟩⟩
  obtain ⟨s, hs⟩ := (extends_iff i a).2 (h _ _ (read a))
  exact ⟨s.val, congrArg Subtype.val hs⟩

/-- The Hom diagram of a walking-injective diagram extends every specified top
map along every componentwise anodyne inclusion, as in the injective lifting
step of HTT A.3.2.27. -/
theorem hom_injective_of_walking (D : J ⥤ SCat.{u})
    (h : ∀ {K L : J ⥤ SSet.{u}} (i : K ⟶ L), (∀ j, SSet.anodyneExtensions (i.app j)) →
      ∀ t : K ⋙ walkingSimplicialArrow ⟶ D, ∃ s : L ⋙ walkingSimplicialArrow ⟶ D,
        whiskerRight i walkingSimplicialArrow ≫ s = t)
    (x y : Label D) (i : K ⟶ L) (hi : ∀ j, SSet.anodyneExtensions (i.app j))
    (a : K ⟶ homDiagram x y) : ∃ b : L ⟶ homDiagram x y, i ≫ b = a :=
  (walking_extensions_iff D i).1 (h i hi) x y a

end
end LeanFormalizations.Quasicategories.EnrichedHomDiagrams
