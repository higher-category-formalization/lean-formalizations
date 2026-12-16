module

public import LeanFormalizations.Quasicategories.ComponentSubcomplex
public import LeanFormalizations.Quasicategories.CylinderMappingComponents
public import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence

import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Comparison of unions of components

A simplicial map that preserves a selection of components restricts to the
corresponding full subcomplexes. Preservation and reflection identify the
source subcomplex with the strict preimage. For Kan complexes, base change
along the target inclusion then preserves a simplicial homotopy equivalence.

For strict cylinder mapping fibers, predicates on homotopy category morphisms
select the spaces of representatives used in [Directed Type Theory, A2, §1][dtt-adjunction].
The comparison realizes the restriction to eligible representatives in
[Phase II 3a I, §4][dtt-cosmos]. The interpretation of the components as
homotopy classes follows Riehl–Verity, [*Elements of ∞-Category Theory*,
Exercise 3.2.i(i)][elements].

The proof uses Mathlib's Apache-2.0 APIs for [simplicial connected components][components]
by Joël Riou (copyright (c) 2026 Joël Riou) and [preimages of simplicial
subcomplexes][subcomplex] by Joël Riou (copyright (c) 2025 Joël Riou).

[dtt-adjunction]: https://github.com/higher-category-formalization/directed-type-theory/blob/d63a8dfb6a436b5d542b22ddfd3334722b48b9c6/okf/phase2/06-adjunction/adjunction-lifts.md#L10-L30
[dtt-cosmos]: https://github.com/higher-category-formalization/directed-type-theory/blob/71ea4d7bdad1fb94a9161ef610d7b3c77338e68b/okf/phase2/07-cosmos/cosmos.md#L62-L68
[elements]: https://math.jhu.edu/~eriehl/elements.pdf#page=86
[components]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/PiZero.lean#L82-L108
[subcomplex]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Subcomplex.lean#L215-L267
-/

public section

open CategoryTheory HomotopicalAlgebra Limits Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

section

variable {X Y : SSet.{u}} (k : X ⟶ Y) (P : π₀ X → Prop) (Q : π₀ Y → Prop)

private theorem componentSubcomplex_preimage :
    (componentSubcomplex Q).preimage k = componentSubcomplex (fun c ↦ Q (mapπ₀ k c)) := by
  ext d x
  change (∀ v : ⦋0⦌ ⟶ d.unop, Q (π₀.mk (Y.map v.op (k.app d x)))) ↔
    ∀ v : ⦋0⦌ ⟶ d.unop, Q (mapπ₀ k (π₀.mk (X.map v.op x)))
  simp only [mapπ₀_mk]
  exact forall_congr' (fun v ↦ by
    have hv := ConcreteCategory.congr_hom (k.naturality v.op) x
    simp only [ConcreteCategory.comp_apply] at hv
    rw [hv])

/-- A simplicial map preserving the selected components restricts to the corresponding
full subcomplexes. -/
@[expose]
def componentSubcomplexMap (h : ∀ c, P c → Q (mapπ₀ k c)) :
    (componentSubcomplex P : SSet.{u}) ⟶ (componentSubcomplex Q : SSet.{u}) :=
  Subcomplex.lift ((componentSubcomplex P).ι ≫ k) (by
    rw [← Subcomplex.image_eq_range, Subcomplex.image_le_iff, componentSubcomplex_preimage]
    intro d x hx v
    exact h _ (hx v))

/-- The restricted map commutes with the inclusions and the original simplicial map. -/
@[reassoc (attr := simp)]
theorem componentSubcomplexMap_ι (h : ∀ c, P c → Q (mapπ₀ k c)) :
    componentSubcomplexMap k P Q h ≫ (componentSubcomplex Q).ι =
      (componentSubcomplex P).ι ≫ k :=
  Subcomplex.lift_ι _ _

/-- Preservation and reflection of selection identify the source with the strict preimage. -/
theorem componentSubcomplex_eq_preimage (h : ∀ c, P c ↔ Q (mapπ₀ k c)) :
    componentSubcomplex P = (componentSubcomplex Q).preimage k := by
  rw [componentSubcomplex_preimage]
  ext d x
  exact forall_congr' (fun _ ↦ h _)

/-- The square of the restricted map and the inclusions is a pullback when the
map preserves and reflects selection. -/
theorem isPullback_componentSubcomplexMap (h : ∀ c, P c ↔ Q (mapπ₀ k c)) :
    IsPullback (componentSubcomplex P).ι (componentSubcomplexMap k P Q (fun c ↦ (h c).1))
      k (componentSubcomplex Q).ι := by
  let f := componentSubcomplexMap k P Q (fun c ↦ (h c).1)
  have w : (componentSubcomplex P).ι ≫ k = f ≫ (componentSubcomplex Q).ι :=
    (componentSubcomplexMap_ι k P Q _).symm
  let l (s : PullbackCone k (componentSubcomplex Q).ι) :
      s.pt ⟶ (componentSubcomplex P : SSet.{u}) := Subcomplex.lift s.fst (by
    rw [componentSubcomplex_eq_preimage k P Q h, ← Subcomplex.preimage_eq_top_iff,
      ← Subcomplex.preimage_comp, s.condition, Subcomplex.preimage_comp, Subcomplex.preimage_ι]
    rfl)
  have h₁ (s : PullbackCone k (componentSubcomplex Q).ι) :
      l s ≫ (componentSubcomplex P).ι = s.fst := Subcomplex.lift_ι _ _
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w l h₁ ?_ ?_)
  · intro s
    apply (cancel_mono (componentSubcomplex Q).ι).1
    rw [Category.assoc, ← w, ← Category.assoc, h₁, s.condition]
  · intro s m hm _
    exact (cancel_mono (componentSubcomplex P).ι).1 (hm.trans (h₁ s).symm)

/-- A homotopy equivalence of Kan complexes preserving and reflecting a selection of
components is a homotopy equivalence on the corresponding full subcomplexes. -/
theorem hasSimplicialHomotopyInverse_componentSubcomplexMap [X.KanComplex] [Y.KanComplex]
    (h : ∀ c, P c ↔ Q (mapπ₀ k c)) (hk : HasSimplicialHomotopyInverse k) :
    HasSimplicialHomotopyInverse (componentSubcomplexMap k P Q (fun c ↦ (h c).1)) := by
  let q := (componentSubcomplex Q).ι
  let : Fibration q := componentSubcomplex_fibration Q
  let : (componentSubcomplex P : SSet.{u}).KanComplex := componentSubcomplex_kanComplex P
  let : (componentSubcomplex Q : SSet.{u}).KanComplex := componentSubcomplex_kanComplex Q
  let : (pullback k q).KanComplex :=
    haveI := kanFibration_pullback_fst k q
    isFibrant_of_fibration (pullback.fst k q)
  let sq := isPullback_componentSubcomplexMap k P Q h
  exact hasSimplicialHomotopyInverse_of_iso_square (pullback.snd k q) _ sq.isoPullback.inv (𝟙 _)
    (by simpa only [Category.comp_id] using sq.isoPullback_inv_snd.symm)
    (hasSimplicialHomotopyInverse_pullback_snd_of_fibration k q hk)

end

section

variable {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]

/-- The full subcomplex of the strict mapping fiber representing the selected morphisms
of the homotopy category. -/
@[expose]
noncomputable def cylinderMappingFiberComponentSubcomplex (x y : X _⦋0⦌)
    (P : (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) → Prop) :
    (cylinderMappingFiber x y).Subcomplex :=
  componentSubcomplex (fun c ↦ P (cylinderMappingFiberComponentsEquiv x y c))

variable (m : X ⟶ Y) (x y : X _⦋0⦌)
    (P : (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) → Prop)
    (Q : (HomotopyCategory.mk (m.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk (m.app (op ⦋0⦌) y)) → Prop)

/-- Actual postcomposition on the full subcomplexes of the strict mapping fibers. -/
@[expose]
noncomputable def cylinderMappingFiberComponentSubcomplexMap
    (h : ∀ f, P f → Q ((mapHomotopyCategory m).map f)) :
    (cylinderMappingFiberComponentSubcomplex x y P : SSet.{u}) ⟶
      (cylinderMappingFiberComponentSubcomplex (m.app _ x) (m.app _ y) Q : SSet.{u}) :=
  componentSubcomplexMap (cylinderMappingFiberMap m x y) _ _ (fun c hc ↦ by
    dsimp
    rw [cylinderMappingFiberComponentsEquiv_naturality]
    exact h _ hc)

/-- Restricted postcomposition agrees with postcomposition after the inclusions. -/
@[reassoc (attr := simp)]
theorem cylinderMappingFiberComponentSubcomplexMap_ι
    (h : ∀ f, P f → Q ((mapHomotopyCategory m).map f)) :
    cylinderMappingFiberComponentSubcomplexMap m x y P Q h ≫
        (cylinderMappingFiberComponentSubcomplex (m.app _ x) (m.app _ y) Q).ι =
      (cylinderMappingFiberComponentSubcomplex x y P).ι ≫ cylinderMappingFiberMap m x y :=
  componentSubcomplexMap_ι _ _ _ _

/-- A categorical equivalence preserving and reflecting the morphism predicates induces a
simplicial homotopy equivalence on the corresponding spaces of representatives. -/
theorem hasSimplicialHomotopyInverse_cylinderMappingFiberComponentSubcomplexMap
    (hm : categoricalEquivalences m) (h : ∀ f, P f ↔ Q ((mapHomotopyCategory m).map f)) :
    HasSimplicialHomotopyInverse
      (cylinderMappingFiberComponentSubcomplexMap m x y P Q (fun f ↦ (h f).1)) := by
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  let : (cylinderMappingFiber (m.app _ x) (m.app _ y)).KanComplex := cylinderMappingFiber_kanComplex _ _
  have hp (c : π₀ (cylinderMappingFiber x y)) : P (cylinderMappingFiberComponentsEquiv x y c) ↔
      Q (cylinderMappingFiberComponentsEquiv (m.app _ x) (m.app _ y)
        (mapπ₀ (cylinderMappingFiberMap m x y) c)) := by
    rw [cylinderMappingFiberComponentsEquiv_naturality]
    exact h _
  exact hasSimplicialHomotopyInverse_componentSubcomplexMap (cylinderMappingFiberMap m x y)
    _ _ hp (hasSimplicialHomotopyInverse_cylinderMappingFiberMap m hm x y)

end

end LeanFormalizations.Quasicategories
