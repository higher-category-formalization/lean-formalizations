module

public import Mathlib.CategoryTheory.MorphismProperty.WeakFactorizationSystem
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The ordinary Hom Leibniz comparison and diagonal lifts

For arrows `i : A ⟶ B` and `p : X ⟶ Y`, the comparison into the pullback of
ordinary hom-sets sends a candidate diagonal to its two composites. Its target
parametrizes commuting squares, and its fibers are the actual types of diagonal
lifts. This realizes the ordinary Set-valued right Leibniz description of lifting
properties, as in Riehl–Verity, Elements, Remark C.2.15.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace LeanFormalizations.OrdinaryHomLeibniz

variable {C : Type u} [Category.{v} C]
variable {A B X Y : C}

/-- Postcomposition by `p` on the ordinary hom-set out of `T`. -/
abbrev postMap (T : C) (p : X ⟶ Y) : (T ⟶ X) ⟶ (T ⟶ Y) :=
  TypeCat.ofHom fun f => f ≫ p

/-- Precomposition by `i` on the ordinary hom-set into `T`. -/
abbrev preMap (T : C) (i : A ⟶ B) : (B ⟶ T) ⟶ (A ⟶ T) :=
  TypeCat.ofHom fun g => i ≫ g

/-- The actual pullback of ordinary hom-sets parametrizing commuting squares from `i` to `p`. -/
abbrev SquareObj (i : A ⟶ B) (p : X ⟶ Y) :=
  Limits.Types.PullbackObj (postMap A p) (preMap Y i)

/-- A candidate diagonal is sent to its two composites, which form a commuting square. -/
def compareFn (i : A ⟶ B) (p : X ⟶ Y) (d : B ⟶ X) : SquareObj i p :=
  ⟨(i ≫ d, d ≫ p), Category.assoc i d p⟩

/-- The ordinary Set-valued right Leibniz Hom map, as a morphism in `Type`. -/
abbrev comparison (i : A ⟶ B) (p : X ⟶ Y) : (B ⟶ X) ⟶ SquareObj i p :=
  TypeCat.ofHom (compareFn i p)

/-- The explicit square object with its two specified projections is a pullback. -/
def actualPullback (i : A ⟶ B) (p : X ⟶ Y) :
    IsLimit (Limits.Types.pullbackCone (postMap A p) (preMap Y i)) :=
  (Limits.Types.pullbackLimitCone _ _).isLimit

/-- The comparison has exactly the two displayed composites as its coordinates. -/
theorem coordinates (i : A ⟶ B) (p : X ⟶ Y) (d : B ⟶ X) :
    (comparison i p d).1.1 = i ≫ d ∧ (comparison i p d).1.2 = d ≫ p :=
  ⟨rfl, rfl⟩

/-- The pullback elements are the actual morphisms between the corresponding objects
of `Arrow C`. -/
def squaresEquiv (i : A ⟶ B) (p : X ⟶ Y) :
    SquareObj i p ≃ (Arrow.mk i ⟶ Arrow.mk p) where
  toFun s := Arrow.homMk s.1.1 s.1.2 s.2
  invFun s := ⟨(s.left, s.right), s.w⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Arrow.hom_ext _ _ rfl rfl

/-- The fiber over a commuting square is equivalent to its actual type of diagonal lifts. -/
def fiberEquiv (i : A ⟶ B) (p : X ⟶ Y) (s : SquareObj i p) :
    {d : B ⟶ X // compareFn i p d = s} ≃
      (show CommSq s.1.1 i p s.1.2 from ⟨s.2⟩).LiftStruct where
  toFun d :=
    { l := d.1
      fac_left := congrArg (fun q : SquareObj i p => q.1.1) d.2
      fac_right := congrArg (fun q : SquareObj i p => q.1.2) d.2 }
  invFun l := ⟨l.l, Subtype.ext (Prod.ext l.fac_left l.fac_right)⟩
  left_inv _ := Subtype.ext rfl
  right_inv l := by
    cases l
    rfl

/-- The ordinary Hom comparison is an epimorphism precisely when the two arrows have
the lifting property. -/
theorem epi_iff_lifting (i : A ⟶ B) (p : X ⟶ Y) :
    Epi (comparison i p) ↔ HasLiftingProperty i p := by
  change Epi (TypeCat.ofHom (compareFn i p)) ↔ HasLiftingProperty i p
  rw [CategoryTheory.ofHom_epi_iff_surjective]
  constructor
  · intro h
    refine ⟨?_⟩
    intro f g sq
    let s : SquareObj i p := ⟨(f, g), sq.w⟩
    obtain ⟨d, hd⟩ := h s
    exact CommSq.HasLift.mk' ((fiberEquiv i p s) ⟨d, hd⟩)
  · intro h s
    let sq : CommSq s.1.1 i p s.1.2 := ⟨s.2⟩
    obtain ⟨l⟩ := (h.sq_hasLift sq).exists_lift
    exact ⟨((fiberEquiv i p s).symm l).1, ((fiberEquiv i p s).symm l).2⟩

/-- For a left and a right arrow of a weak factorization system, the ordinary Hom
comparison is an epimorphism. -/
theorem epi_of_wfs (W₁ W₂ : MorphismProperty C)
    [MorphismProperty.IsWeakFactorizationSystem W₁ W₂]
    (i : A ⟶ B) (p : X ⟶ Y) (hi : W₁ i) (hp : W₂ p) :
    Epi (comparison i p) :=
  (epi_iff_lifting i p).2 (MorphismProperty.hasLiftingProperty_of_wfs i p hi hp)

end LeanFormalizations.OrdinaryHomLeibniz
