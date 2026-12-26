module

public import LeanFormalizations.Quasicategories.RightMappingComparison
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# A cofree test on all degrees of a simplicial Hom

In [HTT A.3.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=879) the
map of Homs of a cofibration is itself a cofibration. For the simplicial case
we use tests which remember evaluations in every degree, not just vertices.
A simplex of the cofree test is a choice of value for every restriction into
every test degree. Maps into it are determined by their identity coordinates.
-/

@[expose] public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (toUnit toUnit_unique)
open scoped Simplicial

universe u w

namespace LeanFormalizations.Quasicategories.CofreeHomProbe

open RightMappingComparison
attribute [local instance] enrichedFunctorCategory
noncomputable section

/-- The product of the cofree simplicial sets on the sets `S d` in their respective degrees. -/
def probe (S : SimplexCategoryᵒᵖ → Type u) : SSet.{u} where
  obj n := ∀ d, (n ⟶ d) → S d
  map f := ↾fun b d θ ↦ b d (f ≫ θ)
  map_id _ := by ext b d θ; simp
  map_comp _ _ := by ext b d θ; simp

variable {S T : SimplexCategoryᵒᵖ → Type u}

/-- Evaluation at the identity coordinates recovers the original functions. -/
def coordinates (X : SSet.{u}) (S : SimplexCategoryᵒᵖ → Type u) :
    (X ⟶ probe S) ≃ (∀ d, X.obj d → S d) where
  toFun f d a := f.app d a d (𝟙 d)
  invFun h := { app := fun _ ↦ ↾fun a d θ ↦ h d (X.map θ a)
                naturality := fun _ _ f ↦ by
                  apply ConcreteCategory.hom_ext; intro a; funext d θ
                  exact congrArg (h d) (ConcreteCategory.congr_hom (X.map_comp f θ).symm a) }
  left_inv f := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a; funext d θ
    have eq := ConcreteCategory.congr_hom (f.naturality θ) a
    have hd := congrArg (fun b : (probe S).obj d ↦ b d (𝟙 d)) eq
    change f.app d (X.map θ a) d (𝟙 d) = f.app n a d (θ ≫ 𝟙 d) at hd
    rw [Category.comp_id] at hd; exact hd
  right_inv h := by funext d a; change h d (X.map (𝟙 d) a) = h d a; rw [X.map_id]; rfl

/-- Postcompose each coordinate by the map on its coefficient set. -/
def probeMap (p : ∀ d, S d → T d) : probe S ⟶ probe T where
  app _ := ↾fun b d θ ↦ p d (b d θ)
  naturality _ _ _ := rfl

/-- Surjectivity in each coefficient set lifts against every simplicial mono;
old values are retained and the prescribed bottom values are covered on the complement. -/
theorem probeMap_rlp (p : ∀ d, S d → T d) (hp : ∀ d, Function.Surjective (p d)) :
    (monomorphisms SSet.{u}).rlp (probeMap p) := by
  classical
  intro X Y i hi
  let : Mono i := hi
  constructor
  intro a b sq
  let top := coordinates X S a
  let bot := coordinates Y T b
  have comp (d) (x : X.obj d) : p d (top d x) = bot d (i.app d x) :=
    congrArg (fun k : X ⟶ probe T ↦ k.app d x d (𝟙 d)) sq.w
  let l d (y : Y.obj d) := if h : ∃ x, i.app d x = y then top d h.choose else (hp d (bot d y)).choose
  have left (d) (x : X.obj d) : l d (i.app d x) = top d x := by
    have h : ∃ z, i.app d z = i.app d x := ⟨x,rfl⟩
    simp only [l, dite_eq_left h]; exact congrArg (top d) (injective_of_mono (i.app d) h.choose_spec)
  have right (d) (y : Y.obj d) : p d (l d y) = bot d y := by
    by_cases h : ∃ x, i.app d x = y
    · rw [← h.choose_spec, left]; exact comp d _
    · simp only [l, dite_eq_right h]; exact (hp d (bot d y)).choose_spec
  let m := (coordinates Y S).symm l
  have hm := (coordinates Y S).apply_symm_apply l
  refine CommSq.HasLift.mk' ⟨m, (coordinates X S).injective ?_, (coordinates Y T).injective ?_⟩
  · funext d x; exact (congrFun (congrFun hm d) (i.app d x)).trans (left d x)
  · funext d y; exact (congrArg (p d) (congrFun (congrFun hm d) y)).trans (right d y)

/-- With an available value in every degree the terminal map of the probe is injective against monos. -/
theorem probe_toUnit_rlp (h : ∀ d, Nonempty (S d)) : (monomorphisms SSet.{u}).rlp (toUnit (probe S)) := by
  intro X Y i hi
  let : Mono i := hi
  constructor
  intro a b _
  let l d := Function.extend (i.app d) (coordinates X S a d) (fun _ ↦ Classical.choice (h d))
  let m := (coordinates Y S).symm l
  have hm := (coordinates Y S).apply_symm_apply l
  refine CommSq.HasLift.mk' ⟨m, (coordinates X S).injective ?_, toUnit_unique ..⟩
  funext d x
  exact (congrFun (congrFun hm d) (i.app d x)).trans ((injective_of_mono (i.app d)).extend_apply _ _ x)

section Enrichment

variable {O : Type u} {V : SimplexCategoryᵒᵖ → Type w} [∀ d, Category.{u} (V d)]
  (P : O → ∀ d, V d)

/-- Choose one object in each coefficient category for each label. Homs are cofree
on the coefficient Homs; identities and composition act coordinate by coordinate. -/
@[instance_reducible] def enrichment : EnrichedCategory SSet.{u} O where
  Hom x y := probe fun d ↦ P x d ⟶ P y d
  id x := { app := fun _ ↦ ↾fun _ d _ ↦ 𝟙 (P x d), naturality := fun _ _ _ ↦ rfl }
  comp _ _ _ := { app := fun _ ↦ ↾fun a d θ ↦ a.1 d θ ≫ a.2 d θ, naturality := fun _ _ _ ↦ rfl }
  id_comp _ _ := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a; funext d θ
    exact Category.id_comp _
  comp_id _ _ := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a; funext d θ
    exact Category.comp_id _
  assoc _ _ _ _ := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a; funext d θ
    exact Category.assoc _ _ _

/-- The enriched category with the original object labels. -/
abbrev category : SCat.{u} := @EnrichedCat.of SSet.{u} _ _ O (enrichment P)

end Enrichment
end
end LeanFormalizations.Quasicategories.CofreeHomProbe
