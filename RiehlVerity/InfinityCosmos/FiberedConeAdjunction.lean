module

public import RiehlVerity.InfinityCosmos.ConeAdjunction
public import RiehlVerity.InfinityCosmos.FiberedEquivalence

/-!
# All limits and colimits via adjunctions over the diagram object

[Elements, Corollary 4.3.5](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=124), p. 110.
For the identity family the comma criteria for limits and colimits
give adjunctions in the enriched slice. The pointed shape comparisons
commute with projection and lift to equivalences in that same slice
by 3.6.4(ii). The unique map to its identity object then transports
the adjunctions in both directions, retaining the full diagram base.

Mathlib [adjunction composition and reversal of equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L161-L291)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Bicategory SimplicialCategory SSet
open scoped Simplicial
universe v u
namespace LeanFormalizations.InfinityCosmos.ConeAdjunction

open LeanFormalizations.Quasicategories HomotopyTwoCategory DiagramLimits

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K : InfinityCosmos C}
    {B : C} {p q : K.Slice B}

private theorem lift (e : Bicategory.Equivalence (of p.left) (of q.left))
    (w : e.hom ≫ ofHom q.projection = ofHom p.projection) :
    Nonempty (Bicategory.Equivalence (of p) (of q)) := by
  let f : p ⟶ q := Slice.homMk e.hom w
  obtain ⟨_, t, _⟩ := Slice.reflectsEquivalence f (g := e.inv) e.unit e.counit
  exact ⟨t⟩

private theorem over (e : Bicategory.Equivalence (of p) (of q)) :
    e.hom ≫ ofHom q.toIdentity = ofHom p.toIdentity :=
  congrArg ofHom (p.toIdentity_unique ((show p ⟶ q from e.hom) ≫ q.toIdentity))

private theorem terminal (e : Bicategory.Equivalence (of p) (of q))
    (h : q.HasFiberedTerminal) : p.HasFiberedTerminal := by
  obtain ⟨r, ⟨a⟩⟩ := h
  unfold Slice.HasFiberedTerminal
  rw [← over e]
  exact ⟨_, ⟨e.adj.comp a⟩⟩

private theorem initial (e : Bicategory.Equivalence (of p) (of q))
    (h : q.HasFiberedInitial) : p.HasFiberedInitial := by
  obtain ⟨l, ⟨a⟩⟩ := h
  unfold Slice.HasFiberedInitial
  rw [← over e]
  exact ⟨_, ⟨a.comp (Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm).adj⟩⟩

variable (K) (J : SSet.{v}) (A : C)

/-- The genuine ordinary cone restriction over the diagram object. -/
noncomputable abbrev conesOver : K.Slice (K.cotensor J A).obj :=
  let : Mono (simplicialJoinInr Δ[0] J) :=
    (isPullback_simplicialJoinInr_color _ _).mono_fst_of_mono
  Slice.mk _ (isofibration_cotensor_restrict K A (simplicialJoinInr Δ[0] J))

/-- The genuine ordinary cocone restriction over the diagram object. -/
noncomputable abbrev coconesOver : K.Slice (K.cotensor J A).obj :=
  let : Mono (simplicialJoinInl J Δ[0]) :=
    (isPullback_simplicialJoinInl_color _ _).mono_fst_of_mono
  Slice.mk _ (isofibration_cotensor_restrict K A (simplicialJoinInl J Δ[0]))

/-- The cone and comma objects are equivalent in the enriched slice over A^J. -/
theorem coneSlice :
    Nonempty (Bicategory.Equivalence (of (conesOver K J A))
      (of (CommaRightSection.commaOver K (K.cotensor J A).diagonal (𝟙 _)))) := by
  obtain ⟨u, hu⟩ := coneComparison K A (Iso.refl (simplicialJoin Δ[0] J))
  rw [Iso.refl_hom, Category.comp_id] at hu
  exact lift u hu

/-- The cocone comparison in the enriched slice uses the domain projection. -/
theorem coconeSlice :
    Nonempty (Bicategory.Equivalence (of (coconesOver K J A))
      (of (CommaLeftSection.commaOver K (K.cotensor J A).diagonal (𝟙 _)))) := by
  obtain ⟨u, hu⟩ := coconeComparison K A (Iso.refl (simplicialJoin J Δ[0]))
  rw [Iso.refl_hom, Category.comp_id] at hu
  exact lift u hu

/-- All limits of shape J exist precisely when cone restriction has a
right adjoint over the entire diagram object. -/
theorem limits_iff :
    HasLimitsOfShape K J A ↔ (conesOver K J A).HasFiberedTerminal := by
  obtain ⟨e⟩ := coneSlice K J A
  refine (hasLimitsOfShape_iff_id K J A).trans
    ((hasLimit_iff_fiberedTerminal K J A (𝟙 _)).trans ?_)
  exact ⟨terminal e, terminal (Bicategory.Equivalence.mkOfAdjointifyCounit
    e.counit.symm e.unit.symm)⟩

/-- All colimits of shape J exist precisely when cocone restriction has a
left adjoint over the entire diagram object. -/
theorem colimits_iff :
    HasColimitsOfShape K J A ↔ (coconesOver K J A).HasFiberedInitial := by
  obtain ⟨e⟩ := coconeSlice K J A
  refine (hasColimitsOfShape_iff_id K J A).trans
    ((hasColimit_iff_fiberedInitial K J A (𝟙 _)).trans ?_)
  exact ⟨initial e, initial (Bicategory.Equivalence.mkOfAdjointifyCounit
    e.counit.symm e.unit.symm)⟩

end LeanFormalizations.InfinityCosmos.ConeAdjunction
