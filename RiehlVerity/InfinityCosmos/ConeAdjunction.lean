module

public import RiehlVerity.InfinityCosmos.CotensorRestrictionEquivalence
public import RiehlVerity.InfinityCosmos.FatJoinCones
public import RiehlVerity.InfinityCosmos.TerminalCones
public import RiehlVerity.InfinityCosmos.RepresentableEquivalenceClosure
public import RiehlVerity.InfinityCosmos.DiagramRestriction
public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryRepresentables
public import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
public import RiehlVerity.Quasicategories.FatConeComparison

/-!
# From diagonal adjoints to strict adjoint sections for cone restriction

[Elements, 4.3.5 and 4.3.8](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=124), pp. 110–111.
For [Elements 4.2.6](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=120)
we keep both the restriction and vertex equations of the same comparison.
The forward directions used in the square criteria. Apply the identity family
in the comma object, compose along a representable equivalence over the diagram
object and rectify using the actual monic inclusion. The isomorphism of
shapes allows the consumer to use the product square directly.

Mathlib [composition of adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L121-L165)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno), Apache-2.0,
see `LICENSES/Mathlib-Apache-2.0.txt`. The invertibility steps follow the
composition arguments of `CommaRightSection` and `CommaLeftSection`.
-/

public section
open CategoryTheory Bicategory SimplicialCategory SSet
open scoped Simplicial
universe v u
namespace LeanFormalizations.InfinityCosmos.ConeAdjunction
open LeanFormalizations.Quasicategories HomotopyTwoCategory DiagramLimits

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
    (A : C) {J L : SSet.{v}}

section Transport

variable {M : Type*} [Bicategory M] {X Y Z : M}

private theorem right (e : Bicategory.Equivalence X Y) (p : Y ⟶ Z)
    (h : HasRightAdjointRightInverse p) : HasRightAdjointRightInverse (e.hom ≫ p) := by
  obtain ⟨r, a, ha⟩ := h
  have : IsIso e.adj.counit := e.counit.isIso_hom
  refine ⟨_, e.adj.comp a, ?_⟩
  change IsIso (Bicategory.Adjunction.compCounit e.adj a)
  unfold Bicategory.Adjunction.compCounit bicategoricalComp
  infer_instance

private theorem left (e : Bicategory.Equivalence X Y) (p : Y ⟶ Z)
    (h : HasLeftAdjointRightInverse p) : HasLeftAdjointRightInverse (e.hom ≫ p) := by
  obtain ⟨l, a, ha⟩ := h
  let j := Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm
  have : IsIso j.adj.unit := j.unit.isIso_hom
  refine ⟨_, a.comp j.adj, ?_⟩
  change IsIso (Bicategory.Adjunction.compUnit a j.adj)
  unfold Bicategory.Adjunction.compUnit bicategoricalComp
  infer_instance

end Transport

private theorem transfer {W : SSet.{v}} {B : C}
    (e : B ≅ (K.cotensor W A).obj) (k : W ⟶ L) (hk : categoricalEquivalences k) :
    ∃ u : Bicategory.Equivalence (diagrams K L A) (of B),
      ∀ {I : SSet.{v}} (T : SimplicialCotensor I A) (i : I ⟶ W) (q : B ⟶ T.obj),
        e.hom ≫ (K.cotensor W A).restrict T i = q →
          u.hom ≫ ofHom q = ofHom ((K.cotensor L A).restrict T (i ≫ k)) := by
  have he : IsRepresentableEquivalence
      ((K.cotensor L A).restrict (K.cotensor W A) k ≫ e.inv) :=
    (representableEquivalences C).comp_mem _ _ (representableEquivalence_cotensor_restrict K A k hk)
      (IsRepresentableEquivalence.of_isIso _)
  refine ⟨equivalenceOfRepresentableEquivalence K he, ?_⟩
  intro I T i q h
  rw [equivalenceOfRepresentableEquivalence_hom]
  change ((K.cotensor L A).restrict (K.cotensor W A) k ≫ e.inv) ≫ q =
    (K.cotensor L A).restrict T (i ≫ k)
  rw [Category.assoc, ← h, Iso.inv_hom_id_assoc, ← SimplicialCotensor.restrict_comp]

/-- The cone comparison preserves both diagram and vertex. -/
theorem coneEndpoints (e : simplicialJoin Δ[0] J ≅ L) :
    ∃ u : Bicategory.Equivalence (diagrams K L A) (of (comma K (K.cotensor J A).diagonal (𝟙 _))),
      u.hom ≫ ofHom (commaP1 K (K.cotensor J A).diagonal (𝟙 _)) =
        restriction K A (simplicialJoinInr Δ[0] J ≫ e.hom) ∧
      u.hom ≫ ofHom (commaP0 K (K.cotensor J A).diagonal (𝟙 _)) =
        ofHom ((K.cotensor L A).restrict (SimplicialCotensor.unit A)
          (FatConeComparison.coneVertex J ≫ e.hom)) := by
  obtain ⟨k, hk, w, v⟩ := FatConeComparison.coneEndpoints J
  obtain ⟨u, hu⟩ := transfer K A (FatJoinCones.coneIso K J A) (k ≫ e.hom)
    (categoricalEquivalences.comp_mem _ _ hk (categoricalEquivalences.of_isIso _))
  have p := hu _ _ _ (FatJoinCones.coneIso_right K J A)
  have q := hu _ _ _ (FatJoinCones.coneIso_left K J A)
  rw [← Category.assoc, w] at p
  rw [← Category.assoc, v] at q
  exact ⟨u, p, q⟩

/-- The cone comparison commutes strictly with diagram restriction. -/
theorem coneComparison (e : simplicialJoin Δ[0] J ≅ L) :
    ∃ u : Bicategory.Equivalence (diagrams K L A) (of (comma K (K.cotensor J A).diagonal (𝟙 _))),
      u.hom ≫ ofHom (commaP1 K (K.cotensor J A).diagonal (𝟙 _)) =
        restriction K A (simplicialJoinInr Δ[0] J ≫ e.hom) := by
  obtain ⟨u, hu, _⟩ := coneEndpoints K A e
  exact ⟨u, hu⟩

/-- When the diagonal has a right adjoint, restriction to the diagram
from any presentation of the ordinary cone has a strict right adjoint section. -/
theorem cone (e : simplicialJoin Δ[0] J ≅ L) (h : HasLimitsOfShape K J A) :
    Nonempty (StrictRightAdjointRightInverse
      (restriction K A (simplicialJoinInr Δ[0] J ≫ e.hom))) := by
  obtain ⟨u, hu⟩ := coneComparison K A e
  have t := (hasLimit_iff_fiberedTerminal K J A (𝟙 _)).mp ((hasLimitsOfShape_iff_id K J A).mp h)
  have l := right u _ (Slice.hasFiberedTerminal_iff _ |>.mp t)
  change HasRightAdjointRightInverse
    (u.hom ≫ ofHom (commaP1 K (K.cotensor J A).diagonal (𝟙 _))) at l
  rw [hu] at l
  have : Mono (simplicialJoinInr Δ[0] J) :=
    (isPullback_simplicialJoinInr_color _ _).mono_fst_of_mono
  obtain ⟨_, a, _⟩ := l
  obtain ⟨s, _⟩ := exists_strictRightAdjointRightInverse K
    (isofibration_cotensor_restrict K A (simplicialJoinInr Δ[0] J ≫ e.hom)) a
  exact ⟨s⟩

/-- The cocone comparison preserves both diagram and vertex. -/
theorem coconeEndpoints (e : simplicialJoin J Δ[0] ≅ L) :
    ∃ u : Bicategory.Equivalence (diagrams K L A) (of (comma K (𝟙 _) (K.cotensor J A).diagonal)),
      u.hom ≫ ofHom (commaP0 K (𝟙 _) (K.cotensor J A).diagonal) =
        restriction K A (simplicialJoinInl J Δ[0] ≫ e.hom) ∧
      u.hom ≫ ofHom (commaP1 K (𝟙 _) (K.cotensor J A).diagonal) =
        ofHom ((K.cotensor L A).restrict (SimplicialCotensor.unit A)
          (FatConeComparison.coconeVertex J ≫ e.hom)) := by
  obtain ⟨k, hk, w, v⟩ := FatConeComparison.coconeEndpoints J
  obtain ⟨u, hu⟩ := transfer K A (FatJoinCones.coconeIso K J A) (k ≫ e.hom)
    (categoricalEquivalences.comp_mem _ _ hk (categoricalEquivalences.of_isIso _))
  have p := hu _ _ _ (FatJoinCones.coconeIso_left K J A)
  have q := hu _ _ _ (FatJoinCones.coconeIso_right K J A)
  rw [← Category.assoc, w] at p
  rw [← Category.assoc, v] at q
  exact ⟨u, p, q⟩

/-- The cocone comparison commutes strictly with diagram restriction. -/
theorem coconeComparison (e : simplicialJoin J Δ[0] ≅ L) :
    ∃ u : Bicategory.Equivalence (diagrams K L A) (of (comma K (𝟙 _) (K.cotensor J A).diagonal)),
      u.hom ≫ ofHom (commaP0 K (𝟙 _) (K.cotensor J A).diagonal) =
        restriction K A (simplicialJoinInl J Δ[0] ≫ e.hom) := by
  obtain ⟨u, hu, _⟩ := coconeEndpoints K A e
  exact ⟨u, hu⟩

/-- When the diagonal has a left adjoint, restriction to the diagram
from any presentation of the ordinary cocone has a strict left adjoint section. -/
theorem cocone (e : simplicialJoin J Δ[0] ≅ L) (h : HasColimitsOfShape K J A) :
    Nonempty (StrictLeftAdjointRightInverse
      (restriction K A (simplicialJoinInl J Δ[0] ≫ e.hom))) := by
  obtain ⟨u, hu⟩ := coconeComparison K A e
  have t := (hasColimit_iff_fiberedInitial K J A (𝟙 _)).mp ((hasColimitsOfShape_iff_id K J A).mp h)
  have l := left u _ (Slice.hasFiberedInitial_iff _ |>.mp t)
  change HasLeftAdjointRightInverse
    (u.hom ≫ ofHom (commaP0 K (𝟙 _) (K.cotensor J A).diagonal)) at l
  rw [hu] at l
  have : Mono (simplicialJoinInl J Δ[0]) :=
    (isPullback_simplicialJoinInl_color _ _).mono_fst_of_mono
  obtain ⟨_, a, _⟩ := l
  obtain ⟨s, _⟩ := exists_strictLeftAdjointRightInverse K
    (isofibration_cotensor_restrict K A (simplicialJoinInl J Δ[0] ≫ e.hom)) a
  exact ⟨s⟩

end LeanFormalizations.InfinityCosmos.ConeAdjunction
