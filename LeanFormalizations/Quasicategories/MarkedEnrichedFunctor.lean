module

public import LeanFormalizations.Quasicategories.RightMappingCoherentWeightIso

/-!
# Marked enriched functors from a realized right mapping cone

The argument for [HTT Proposition 2.2.2.13](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L388-L404)
specifies a simplicial functor from the realized cone by the images of
its two vertices and a single map on the forward Hom. We prove this for
any simplicial category of the same shape. The target objects may coincide.
-/

public section

open CategoryTheory EnrichedCategory Opposite
open scoped Simplicial MonoidalCategory

universe u

namespace LeanFormalizations.Quasicategories
open RightMappingComparison

noncomputable section
attribute [local instance] enrichedFunctorCategory

variable {A C : SCat.{u}} {x y : A}

/-- Enriched functors with prescribed images of two objects. -/
abbrev MarkedEnrichedFunctor (x y : A) (X Y : C) :=
  { F : EnrichedFunctor SSet.{u} A C // F.obj x = X ∧ F.obj y = Y }

namespace EnrichedMarkedShape

variable (s : EnrichedMarkedShape x y)

private theorem id_comp_at (a b : A) (d : SimplexCategoryᵒᵖ)
    (f : (a ⟶[SSet.{u}] b).obj d) :
    (eComp SSet.{u} a a b).app d ((eId SSet.{u} a).app d PUnit.unit, f) = f :=
  congrArg (fun k : (a ⟶[SSet.{u}] b) ⟶ (a ⟶[SSet.{u}] b) ↦ k.app d f)
    (e_id_comp SSet.{u} a b)

private theorem comp_id_at (a b : A) (d : SimplexCategoryᵒᵖ)
    (f : (a ⟶[SSet.{u}] b).obj d) :
    (eComp SSet.{u} a b b).app d (f, (eId SSet.{u} b).app d PUnit.unit) = f :=
  congrArg (fun k : (a ⟶[SSet.{u}] b) ⟶ (a ⟶[SSet.{u}] b) ↦ k.app d f)
    (e_comp_id SSet.{u} a b)

include s in
-- Any composable pair of simplices contains an identity.
private theorem preservesComposition (F : A → C)
    (m : ∀ a b : A, (a ⟶[SSet.{u}] b) ⟶ (F a ⟶[SSet.{u}] F b))
    (hm : ∀ a : A, eId SSet.{u} a ≫ m a a = eId SSet.{u} (F a)) (a b c : A) :
    eComp SSet.{u} a b c ≫ m a c =
      (m a b ⊗ₘ m b c) ≫ eComp SSet.{u} (F a) (F b) (F c) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, g⟩
  change (m a c).app d ((eComp SSet.{u} a b c).app d (f, g)) =
    (eComp SSet.{u} (F a) (F b) (F c)).app d ((m a b).app d f, (m b c).app d g)
  have hi (z : A) : (m z z).app d ((eId SSet.{u} z).app d PUnit.unit) =
      (eId SSet.{u} (F z)).app d PUnit.unit :=
    congrArg (fun k ↦ k.app d PUnit.unit) (hm z)
  rcases s.cover b with rfl | rfl
  · have e : a = b := (s.cover a).resolve_right fun h ↦ by
      subst a
      exact (s.back d.unop.len).false f
    subst a
    rw [s.endo_eq b (d := d.unop.len) f, hi, id_comp_at, id_comp_at]
  · have e : c = b := (s.cover c).resolve_left fun h ↦ by
      subst c
      exact (s.back d.unop.len).false g
    subst c
    rw [s.endo_eq b (d := d.unop.len) g, hi, comp_id_at, comp_id_at]

private def diagonal (a : A) (b : C) :
    (a ⟶[SSet.{u}] a) ⟶ (b ⟶[SSet.{u}] b) :=
  (show (a ⟶[SSet.{u}] a) ⟶ 𝟙_ SSet.{u} from
    { app := fun _ ↦ ↾fun _ ↦ PUnit.unit
      naturality := fun _ _ _ ↦ rfl }) ≫ eId SSet.{u} b

private def extendMap (s : EnrichedMarkedShape x y) (F : A → C)
    (k : (x ⟶[SSet.{u}] y) ⟶ (F x ⟶[SSet.{u}] F y)) (a b : A) :
    (a ⟶[SSet.{u}] b) ⟶ (F a ⟶[SSet.{u}] F b) := by
  classical
  exact if e : a = b then by
    subst b
    exact diagonal a (F a)
  else if h : a = x ∧ b = y then by
    rw [h.1, h.2]
    exact k
  else by
    have ea : a = y := (s.cover a).resolve_left fun ha ↦
      h ⟨ha, (s.cover b).resolve_left fun hb ↦ e (ha.trans hb.symm)⟩
    have eb : b = x := (s.cover b).resolve_right fun hb ↦ e (ea.trans hb.symm)
    subst a b
    exact { app := fun d ↦ ↾fun f ↦ ((s.back d.unop.len).false f).elim
            naturality := fun d _ _ ↦ ConcreteCategory.hom_ext _ _ fun f ↦
              ((s.back d.unop.len).false f).elim }

private theorem extendMap_id (F : A → C)
    (k : (x ⟶[SSet.{u}] y) ⟶ (F x ⟶[SSet.{u}] F y)) (a : A) :
    eId SSet.{u} a ≫ s.extendMap F k a a = eId SSet.{u} (F a) := by
  rw [extendMap, dite_eq_left rfl]
  rfl

private theorem extendMap_forward (F : A → C)
    (k : (x ⟶[SSet.{u}] y) ⟶ (F x ⟶[SSet.{u}] F y)) :
    s.extendMap F k x y = k := by
  rw [extendMap, dite_eq_right s.distinct, dite_eq_left (And.intro rfl rfl)]
  rfl

private theorem endo_ext (a : A) {D : SSet.{u}} (m n : (a ⟶[SSet.{u}] a) ⟶ D)
    (h : eId SSet.{u} a ≫ m = eId SSet.{u} a ≫ n)
    (s : EnrichedMarkedShape x y) : m = n := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro f
  rw [s.endo_eq a (d := d.unop.len) f]
  exact congrArg (fun k ↦ k.app d PUnit.unit) h

private theorem transport_id {a b : C} (e : a = b) :
    eId SSet.{u} a ≫ eqToHom (by rw [e]) = eId SSet.{u} b := by
  subst b
  exact Category.comp_id _

include s in
private theorem ext {F G : EnrichedFunctor SSet.{u} A C} (hx : F.obj x = G.obj x)
    (hy : F.obj y = G.obj y) (h : homMap F hx hy = G.map x y) : F = G := by
  have ho (a : A) : F.obj a = G.obj a := by
    rcases s.cover a with rfl | rfl
    · exact hx
    · exact hy
  refine EnrichedFunctor.ext SSet.{u} ho fun a b ↦ ?_
  rcases s.cover a with rfl | rfl <;> rcases s.cover b with rfl | rfl
  · apply endo_ext _ _ _ _ s
    rw [EnrichedFunctor.map_id_assoc, EnrichedFunctor.map_id, transport_id (ho _)]
  · exact h
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    exact fun f ↦ ((s.back d.unop.len).false f).elim
  · apply endo_ext _ _ _ _ s
    rw [EnrichedFunctor.map_id_assoc, EnrichedFunctor.map_id, transport_id (ho _)]

include s in
private theorem exists_extension (F : A → C) {X Y : C} (hx : F x = X) (hy : F y = Y)
    (k : (x ⟶[SSet.{u}] y) ⟶ (X ⟶[SSet.{u}] Y)) :
    ∃ G : MarkedEnrichedFunctor x y X Y, homMap G.val G.property.1 G.property.2 = k := by
  subst X Y
  let G : EnrichedFunctor SSet.{u} A C :=
    { obj := F
      map := s.extendMap F k
      map_id := s.extendMap_id F k
      map_comp := s.preservesComposition F _ (s.extendMap_id F k) }
  refine ⟨⟨G, rfl, rfl⟩, ?_⟩
  exact (Category.comp_id _).trans (s.extendMap_forward F k)

include s in
/-- Each map on the forward Hom extends to exactly one marked enriched functor. -/
theorem bijective_homMap (X Y : C) :
    Function.Bijective (fun F : MarkedEnrichedFunctor x y X Y ↦
      homMap F.val F.property.1 F.property.2) := by
  classical
  constructor
  · rintro ⟨F, hx, hy⟩ ⟨G, hx', hy'⟩ h
    subst X Y
    apply Subtype.ext
    exact (s.ext (F := G) (G := F) hx' hy' (h.symm.trans (Category.comp_id _))).symm
  · intro k
    exact s.exists_extension (fun a ↦ if a = x then X else Y)
      (ite_eq_left rfl) (ite_eq_right (Ne.symm s.distinct)) k

/-- The map on the forward Hom determines the entire marked enriched functor.
No assumption on the target or its two chosen objects is needed. -/
@[expose] def functorEquiv (s : EnrichedMarkedShape x y) (X Y : C) :
    MarkedEnrichedFunctor x y X Y ≃ ((x ⟶[SSet.{u}] y) ⟶ (X ⟶[SSet.{u}] Y)) :=
  Equiv.ofBijective _ (s.bijective_homMap X Y)

/-- The forward action includes the transports to both prescribed objects. -/
theorem functorEquiv_apply (X Y : C) (F : MarkedEnrichedFunctor x y X Y) :
    s.functorEquiv X Y F = homMap F.val F.property.1 F.property.2 := rfl

end EnrichedMarkedShape

open CoherentWeight

variable {R : SSet.{u} ⥤ SCat.{u}} (v : R ⋙ objects ≅ vertices)
  (e : SSet.stdSimplex ⋙ R ≅ ordinals) (h : Preserves R)

/-- Enriched functors from the realized cone with fixed vertex images are
classified by simplicial maps from the coherent weight Q to the target Hom. -/
@[expose] def rightMappingCoherentFunctorEquiv (n : ℕ) (X Y : C) :
    MarkedEnrichedFunctor (vertex R v (source ⦋n⦌)) (vertex R v (target ⦋n⦌)) X Y ≃
      ((rightMappingCoherentWeight R v).obj ⦋n⦌ ⟶ (X ⟶[SSet.{u}] Y)) :=
  (rightMappingCoherentMarkedShape v e h n).functorEquiv X Y

/-- This classification sends an enriched functor to its transported forward Hom map. -/
theorem rightMappingCoherentFunctorEquiv_apply (n : ℕ) (X Y : C)
    (F : MarkedEnrichedFunctor (vertex R v (source ⦋n⦌)) (vertex R v (target ⦋n⦌)) X Y) :
    rightMappingCoherentFunctorEquiv v e h n X Y F =
      homMap F.val F.property.1 F.property.2 := rfl

end
end LeanFormalizations.Quasicategories
