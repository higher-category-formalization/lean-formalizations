module

public import LeanFormalizations.Quasicategories.FilteredDiagrams
public import LeanFormalizations.Quasicategories.PosetSimplexAppend

/-!
# Right cones on nerves of posets with a greatest element

Appending the greatest element to each simplex defines a retraction of the right
cone inclusion. HTT Example 5.3.1.9 then gives filteredness at every regular
cardinal, as in the greatest-element case of Example 5.3.1.8.
-/

public section

open CategoryTheory Opposite MonoidalCategory AugmentedSimplexCategory
open scoped Simplicial CategoryTheory.MonoidalCategory.ExternalProduct

universe u v

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {P : Type u} [PartialOrder P] [OrderTop P]

local notation "A" => terminalAugmentation.obj (nerve P)
local notation "empty" => (WithInitial.star : AugmentedSimplexCategory)

private def topSimplex (q : AugmentedSimplexCategory) : (A).obj (op q) :=
  match q with
  | .star => PUnit.unit
  | .of q => (Functor.const (Fin (q.len + 1))).obj (⊤ : P)

private def appendTop (p q : AugmentedSimplexCategory) :
    (A).obj (op p) → (A).obj (op (p ⊗ q)) :=
  match p, q with
  | .star, q => fun _ ↦ topSimplex q
  | .of _, .star => id
  | .of _, .of q => fun f ↦ appendUpperBound q f ⊤ (fun _ ↦ le_top)

private theorem appendTop_left (p q : AugmentedSimplexCategory) (x : (A).obj (op p)) :
    (A).map (inl p q).op (appendTop p q x) = x := by
  cases p with
  | star => exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
  | of p =>
    cases q with
    | star => rfl
    | of q => exact nerve_map_inl'_appendUpperBound x ⊤ (fun _ ↦ le_top)

private theorem appendTop_right (p q : AugmentedSimplexCategory) (x : (A).obj (op p)) :
    (A).map (inr p q).op (appendTop p q x) = topSimplex q := by
  cases q with
  | star => exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
  | of q =>
    cases p with
    | star => rfl
    | of p => exact nerve_map_inr'_appendUpperBound x ⊤ (fun _ ↦ le_top)

-- The two ordinal blocks account for every vertex, and a simplex of a poset
-- nerve is determined by its vertices.
omit [OrderTop P] in
private theorem augmentedNerve_ext (p q : AugmentedSimplexCategory) {x y : (A).obj (op (p ⊗ q))}
    (hl : (A).map (inl p q).op x = (A).map (inl p q).op y)
    (hr : (A).map (inr p q).op x = (A).map (inr p q).op y) : x = y := by
  cases p with
  | star =>
    cases q with
    | star => exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
    | of q => exact hr
  | of p =>
    cases q with
    | star => exact hl
    | of q =>
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      let j := i.cast (Nat.succ_add p.len (q.len + 1)).symm
      have hi : i = j.cast (Nat.succ_add p.len (q.len + 1)) := by simp [j]
      rw [hi]
      cases j using Fin.addCases with
      | left a =>
        have h := congrArg (fun s : ComposableArrows P p.len ↦ s.obj a) hl
        change x.obj ((inl' p q).toOrderHom a) = y.obj ((inl' p q).toOrderHom a) at h
        simpa only [inl'_eval] using h
      | right a =>
        have h := congrArg (fun s : ComposableArrows P q.len ↦ s.obj a) hr
        change x.obj ((inr' p q).toOrderHom a) = y.obj ((inr' p q).toOrderHom a) at h
        simpa only [inr'_eval] using h

private theorem map_topSimplex {p q : AugmentedSimplexCategory} (f : p ⟶ q) :
    (A).map f.op (topSimplex q) = topSimplex p := by
  cases p with
  | star => exact Subsingleton.elim (α := PUnit.{u + 1}) _ _
  | of p =>
    cases q with
    | star => cases f
    | of q => exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)

private theorem map_appendTop {p p' q q' : AugmentedSimplexCategory} (f : p ⟶ p') (g : q ⟶ q')
    (x : (A).obj (op p')) :
    (A).map (f ⊗ₘ g).op (appendTop p' q' x) = appendTop p q ((A).map f.op x) := by
  apply augmentedNerve_ext p q
  · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, inl_comp_tensorHom,
      op_comp, Functor.map_comp, ConcreteCategory.comp_apply, appendTop_left, appendTop_left]
  · rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, inr_comp_tensorHom,
      op_comp, Functor.map_comp, ConcreteCategory.comp_apply, appendTop_right, map_topSimplex,
      appendTop_right]

private def topConeUnit :
    ((A) ⊠ terminalAugmentation.obj (Δ[0] : SSet.{u})) ⟶ augmentedOrdinalSum ⋙ (A) where
  app pq := ↾fun xy ↦ appendTop pq.1.unop pq.2.unop xy.1
  naturality {p q} f := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (map_appendTop f.1.unop f.2.unop x.1).symm

private def topConeDesc :
    augmentedJoinBifunctor.obj ((A), terminalAugmentation.obj (Δ[0] : SSet.{u})) ⟶ (A) :=
  Functor.descOfIsLeftKanExtension
    (augmentedOrdinalSum.lan.obj ((A) ⊠ terminalAugmentation.obj (Δ[0] : SSet.{u})))
    (augmentedOrdinalSum.lanUnit.app _) (A) (topConeUnit (P := P))

/-- Retract the right cone on the nerve of a poset by sending the cone vertex to
its greatest element. -/
def posetNerveConeRetraction (P : Type u) [PartialOrder P] [OrderTop P] :
    simplicialJoin (nerve P) (Δ[0] : SSet.{u}) ⟶ nerve P :=
  ((Functor.whiskeringLeft _ _ _).obj AugmentedSimplexCategory.inclusion.op).map
    (topConeDesc (P := P))

/-- The retraction is the identity on the original nerve. -/
theorem simplicialJoinInl_posetNerveConeRetraction (P : Type u) [PartialOrder P] [OrderTop P] :
    simplicialJoinInl (nerve P) Δ[0] ≫ posetNerveConeRetraction P = 𝟙 (nerve P) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  let F := terminalAugmentation.obj (nerve P)
  have h := Functor.descOfIsLeftKanExtension_fac_app
    (augmentedOrdinalSum.lan.obj (F ⊠ terminalAugmentation.obj (Δ[0] : SSet.{u})))
    (augmentedOrdinalSum.lanUnit.app _) F (topConeUnit (P := P))
    (AugmentedSimplexCategory.inclusion.op.obj d, op empty)
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h (x, PUnit.unit)

/-- The nerve of a poset with a greatest element is filtered at every regular cardinal. -/
theorem isKappaFiltered_nerve_of_orderTop (P : Type u) [PartialOrder P] [OrderTop P]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) : IsKappaFiltered (nerve P) κ :=
  isKappaFiltered_of_retract hκ (posetNerveConeRetraction P)
    (simplicialJoinInl_posetNerveConeRetraction P)

-- The cone vertex is sent to the greatest vertex of the two-element chain.
example : simplicialJoinInr (nerve (Fin 2)) Δ[0] ≫ posetNerveConeRetraction (Fin 2) =
    SSet.const (ComposableArrows.mk₀ (⊤ : Fin 2)) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  let F := terminalAugmentation.obj (nerve (Fin 2))
  have h := Functor.descOfIsLeftKanExtension_fac_app
    (augmentedOrdinalSum.lan.obj (F ⊠ terminalAugmentation.obj (Δ[0] : SSet.{0})))
    (augmentedOrdinalSum.lanUnit.app _) F (topConeUnit (P := Fin 2))
    (op empty, AugmentedSimplexCategory.inclusion.op.obj d)
  exact ConcreteCategory.congr_hom (CC := fun T : Type ↦ T) h (PUnit.unit, x)

example : IsFiltered (nerve (Fin 2)) :=
  isKappaFiltered_nerve_of_orderTop _ Cardinal.isRegular_aleph0

end

end LeanFormalizations.Quasicategories
