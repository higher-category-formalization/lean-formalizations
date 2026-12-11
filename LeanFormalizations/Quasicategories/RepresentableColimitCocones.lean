module

public import LeanFormalizations.Quasicategories.ColimitConeOpposite
public import LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

import LeanFormalizations.Quasicategories.FibrationDuality

/-!
# Representable comparison for a colimit cocone

The actual restrictions from the whole cocone to its diagram and apex
lift against all monomorphisms. This follows from the two corresponding
limit restrictions after reversing the whole join diagram and both of
its inclusions. The lifts persist after taking the strict fiber at any
chosen target vertex.

See Lurie, *Higher Topos Theory*, Proposition 1.2.9.2, Proposition 1.2.12.4,
and Definition 1.2.13.4, and Cnossen, *Stable Homotopy Theory and Higher
Algebra*, Definition 1.7.1 and Observation 1.7.2.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {J K L M Q Q' X : SSet.{u}}

private theorem rlp_leftJoinExtensionsRestrict_of_iso_factorization
    (j : J ⟶ K) (i : L ⟶ M) (a : J ≅ L) (b : K ≅ M)
    (h : j ≫ b.hom = a.hom ≫ i) (p : M ⟶ X)
    (hp : (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRestrict i p)) :
    (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRestrict j (b.hom ≫ p)) := by
  let W := (monomorphisms SSet.{u}).rlp
  have ha : IsIso (leftJoinExtensionsRestrict a.hom (i ≫ p)) := isIso_leftJoinExtensionsRestrict _ _
  have hb : IsIso (leftJoinExtensionsRestrict b.hom p) := isIso_leftJoinExtensionsRestrict _ _
  have hc : W (leftJoinExtensionsRestrict (a.hom ≫ i) p) := by
    rw [leftJoinExtensionsRestrict_comp, ← Category.assoc]
    rw [W.cancel_right_of_respectsIso, W.cancel_right_of_respectsIso]
    exact hp
  rw [← h, leftJoinExtensionsRestrict_comp, ← Category.assoc, W.cancel_right_of_respectsIso,
    W.cancel_left_of_respectsIso] at hc
  exact hc

private theorem joinExtensions_transport_projection {p q : K ⟶ X} (h : p = q) :
    eqToHom (congrArg joinExtensions h) ≫ joinExtensionsProjection q = joinExtensionsProjection p := by
  subst q
  simp

/-- Restrict an extension of a whole cocone to the original diagram. -/
def colimitCoconeRestriction (p : K ⟶ X) (c : (joinExtensions p) _⦋0⦌) :
    joinExtensions (undercategoryCoconeDiagram p c) ⟶ joinExtensions p :=
  joinExtensionsRestrict (simplicialJoinInl K (Δ[0] : SSet.{u})) (undercategoryCoconeDiagram p c) ≫
    eqToHom (congrArg joinExtensions (simplicialJoinInl_undercategoryCoconeDiagram p c))

/-- Restrict an extension of a whole cocone to its apex. -/
def colimitCoconeApexRestriction (p : K ⟶ X) (c : (joinExtensions p) _⦋0⦌) :
    joinExtensions (undercategoryCoconeDiagram p c) ⟶
      joinExtensions (SSet.const (colimitCoconeApex p c) : (Δ[0] : SSet.{u}) ⟶ X) :=
  joinExtensionsRestrict (simplicialJoinInr K (Δ[0] : SSet.{u})) (undercategoryCoconeDiagram p c) ≫
    eqToHom (congrArg joinExtensions (simplicialJoinInr_undercategoryCoconeDiagram p c))

theorem colimitCoconeRestriction_projection (p : K ⟶ X) (c : (joinExtensions p) _⦋0⦌) :
    colimitCoconeRestriction p c ≫ joinExtensionsProjection p =
      joinExtensionsProjection (undercategoryCoconeDiagram p c) := by
  rw [colimitCoconeRestriction, Category.assoc,
    joinExtensions_transport_projection (simplicialJoinInl_undercategoryCoconeDiagram p c),
    joinExtensionsRestrict_projection]

theorem colimitCoconeApexRestriction_projection (p : K ⟶ X) (c : (joinExtensions p) _⦋0⦌) :
    colimitCoconeApexRestriction p c ≫
      joinExtensionsProjection (SSet.const (colimitCoconeApex p c) : (Δ[0] : SSet.{u}) ⟶ X) =
      joinExtensionsProjection (undercategoryCoconeDiagram p c) := by
  rw [colimitCoconeApexRestriction, Category.assoc,
    joinExtensions_transport_projection (simplicialJoinInr_undercategoryCoconeDiagram p c),
    joinExtensionsRestrict_projection]

/-- The actual restriction from the whole colimit cocone to its diagram lifts all monomorphisms. -/
theorem rlp_colimitCoconeRestriction {p : K ⟶ X} {c : (joinExtensions p) _⦋0⦌}
    (hc : IsColimitCocone p c) :
    (monomorphisms SSet.{u}).rlp (colimitCoconeRestriction p c) := by
  let F := SSet.opFunctor.{u}
  let r := overcategoryConeDiagram (F.map p) (oppositeConeOfCocone p c)
  let W := (monomorphisms SSet.{u}).rlp
  have h := rlp_limitConeRestriction (isLimitCone_oppositeConeOfCocone hc)
  change W _ at h ⊢
  rw [limitConeRestriction, W.cancel_right_of_respectsIso] at h
  have h' := rlp_leftJoinExtensionsRestrict_of_iso_factorization
    (F.map (simplicialJoinInl K (Δ[0] : SSet.{u}))) (simplicialJoinInr (Δ[0] : SSet.{u}) K.op)
    (Iso.refl _) (oppositeUnderJoinSimplexIso K ⦋0⦌) (by
      simpa only [Iso.refl_hom, Category.id_comp] using oppositeUnderJoinSimplexIso_fixed K ⦋0⦌)
    r h
  rw [oppositeConeOfCocone_wholeDiagram p c] at h'
  rw [colimitCoconeRestriction, W.cancel_right_of_respectsIso]
  exact rlp_monomorphisms_joinExtensionsRestrict_of_op _ _ h'

/-- The actual restriction to the apex of any cocone lifts all monomorphisms. -/
theorem rlp_colimitCoconeApexRestriction [X.Quasicategory]
    (p : K ⟶ X) (c : (joinExtensions p) _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (colimitCoconeApexRestriction p c) := by
  let F := SSet.opFunctor.{u}
  let r := overcategoryConeDiagram (F.map p) (oppositeConeOfCocone p c)
  let W := (monomorphisms SSet.{u}).rlp
  let : X.op.Quasicategory := quasicategory_op
  have h := rlp_limitConeApexRestriction (F.map p) (oppositeConeOfCocone p c)
  change W _ at h ⊢
  rw [limitConeApexRestriction, W.cancel_right_of_respectsIso] at h
  have h' := rlp_leftJoinExtensionsRestrict_of_iso_factorization
    (F.map (simplicialJoinInr K (Δ[0] : SSet.{u}))) (simplicialJoinInl (Δ[0] : SSet.{u}) K.op)
    (SSet.stdSimplex.opIso ⦋0⦌) (oppositeUnderJoinSimplexIso K ⦋0⦌)
    (oppositeUnderJoinSimplexIso_free K ⦋0⦌) r h
  rw [oppositeConeOfCocone_wholeDiagram p c] at h'
  rw [colimitCoconeApexRestriction, W.cancel_right_of_respectsIso]
  exact rlp_monomorphisms_joinExtensionsRestrict_of_op _ _ h'

/-- The left mapping simplicial set from a vertex to a specified target vertex. -/
@[expose]
def leftMappingSpace (x y : X _⦋0⦌) : SSet.{u} :=
  pullback (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
    (SSet.const y : (Δ[0] : SSet.{u}) ⟶ X)

private def mapStrictFiberAtVertex {π : Q ⟶ X} {π' : Q' ⟶ X} (f : Q ⟶ Q')
    (h : f ≫ π' = π) (x : X _⦋0⦌) :
    pullback π (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ⟶
      pullback π' (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) :=
  pullback.lift (pullback.fst _ _ ≫ f) (pullback.snd _ _) (by
    rw [Category.assoc, h, pullback.condition])

private theorem rlp_mapStrictFiberAtVertex {π : Q ⟶ X} {π' : Q' ⟶ X} (f : Q ⟶ Q')
    (h : f ≫ π' = π) (x : X _⦋0⦌) (hf : (monomorphisms SSet.{u}).rlp f) :
    (monomorphisms SSet.{u}).rlp (mapStrictFiberAtVertex f h x) := by
  let s : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let m := mapStrictFiberAtVertex f h x
  have pb : IsPullback (pullback.fst π s) m f (pullback.fst π' s) := by
    refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback π' s)
    · have hs : m ≫ pullback.snd π' s = pullback.snd π s := pullback.lift_snd _ _ _
      rw [hs, h]
      exact IsPullback.of_hasPullback _ _
    · exact (pullback.lift_fst _ _ _).symm
  exact (monomorphisms SSet.{u}).rlp.of_isPullback pb hf

/-- Restrict cocones into a fixed target from the whole cocone to its diagram. -/
def colimitCoconeRestrictionAtVertex (p : K ⟶ X) (c : (joinExtensions p) _⦋0⦌) (x : X _⦋0⦌) :
    pullback (joinExtensionsProjection (undercategoryCoconeDiagram p c))
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ⟶
      pullback (joinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) :=
  mapStrictFiberAtVertex (colimitCoconeRestriction p c) (colimitCoconeRestriction_projection p c) x

/-- Restrict cocones into a fixed target from the whole cocone to its apex. -/
def colimitCoconeApexRestrictionAtVertex (p : K ⟶ X) (c : (joinExtensions p) _⦋0⦌) (x : X _⦋0⦌) :
    pullback (joinExtensionsProjection (undercategoryCoconeDiagram p c))
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ⟶
      leftMappingSpace (colimitCoconeApex p c) x :=
  mapStrictFiberAtVertex (colimitCoconeApexRestriction p c) (colimitCoconeApexRestriction_projection p c) x

/-- The fixed-target restriction to the apex lifts all monomorphisms. -/
theorem rlp_colimitCoconeApexRestrictionAtVertex [X.Quasicategory]
    (p : K ⟶ X) (c : (joinExtensions p) _⦋0⦌) (x : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (colimitCoconeApexRestrictionAtVertex p c x) :=
  rlp_mapStrictFiberAtVertex _ _ x (rlp_colimitCoconeApexRestriction p c)

/-- The fixed-target restriction to the colimit diagram lifts all monomorphisms. -/
theorem rlp_colimitCoconeRestrictionAtVertex
    {p : K ⟶ X} {c : (joinExtensions p) _⦋0⦌} (hc : IsColimitCocone p c) (x : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (colimitCoconeRestrictionAtVertex p c x) :=
  rlp_mapStrictFiberAtVertex _ _ x (rlp_colimitCoconeRestriction hc)

/-- The section of apex restriction gives a categorical equivalence from maps out of the colimit
apex to cocones into the same fixed target. -/
theorem exists_colimitCoconeRepresentableComparison [X.Quasicategory]
    {p : K ⟶ X} {c : (joinExtensions p) _⦋0⦌} (hc : IsColimitCocone p c) (x : X _⦋0⦌) :
    ∃ s : leftMappingSpace (colimitCoconeApex p c) x ⟶
        pullback (joinExtensionsProjection (undercategoryCoconeDiagram p c))
          (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X),
      s ≫ colimitCoconeApexRestrictionAtVertex p c x = 𝟙 _ ∧
        SSet.categoricalEquivalences (s ≫ colimitCoconeRestrictionAtVertex p c x) := by
  obtain ⟨s, H, hs, h₀, h₁, _⟩ :=
    SSet.exists_coherentSection_of_rlp_monomorphisms (rlp_colimitCoconeApexRestrictionAtVertex p c x)
  have he := (SSet.categoricalEquivalences_of_coherentDeformationRetraction hs H h₀ h₁).2
  exact ⟨s, hs, SSet.categoricalEquivalences.comp_mem _ _ he
    (SSet.categoricalEquivalence_of_rlp_monomorphisms (rlp_colimitCoconeRestrictionAtVertex hc x))⟩

end

end LeanFormalizations.Quasicategories
