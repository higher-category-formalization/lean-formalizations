module

public import LeanFormalizations.Quasicategories.RightMappingWeightPushout
public import LeanFormalizations.Quasicategories.MixedPushoutHom
public import LeanFormalizations.Quasicategories.MixedPathQuotient
public import LeanFormalizations.Quasicategories.SimplicialThickeningJoin

/-!
# The coherent Hom weight is the quotient of subdivision

In [HTT §2.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L261-L283)
the forward Hom of the realization of the collapsed cone Jⁿ is described
by a quotient of the subdivision of the standard simplex. We compute this
Hom in each degree and prove compatibility both with restriction of
simplices and with all ordinal operators in the weight.

We also compute the other three Hom objects and show that the two marked
vertices exhaust the objects. These are the remaining shape conditions used
to describe enriched functors out of the realization in
[HTT Proposition 2.2.2.13](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L388-L404).
-/

public section

open CategoryTheory Limits EnrichedCategory Opposite AugmentedSimplexCategory
open scoped Simplicial MonoidalCategory

universe u

namespace LeanFormalizations.Quasicategories
open RightMappingComparison MixedPathQuotient MixedCategoryPushout MixedPushoutHom
  RightMappingWeightPushout

noncomputable section
attribute [local instance] enrichedFunctorCategory

/-- A simplicial category on two marked objects with only identities on
each object and no arrows from the second to the first. -/
structure EnrichedMarkedShape {A : SCat.{u}} (x y : A) : Prop where
  distinct : x ≠ y
  cover : ∀ z : A, z = x ∨ z = y
  endo : ∀ (z : A) (d : ℕ), Subsingleton ((z ⟶[SSet.{u}] z) _⦋d⦌)
  back : ∀ d : ℕ, IsEmpty ((y ⟶[SSet.{u}] x) _⦋d⦌)

/-- The unique endomorphism simplex in each degree is the enriched identity. -/
theorem EnrichedMarkedShape.endo_eq {A : SCat.{u}} {x y : A} (s : EnrichedMarkedShape x y)
    (z : A) {d : ℕ} (a : (z ⟶[SSet.{u}] z) _⦋d⦌) :
    a = (eId SSet.{u} z).app (op ⦋d⦌) PUnit.unit :=
  (s.endo z d).elim _ _

namespace CoherentWeight

/-- The cosimplicial simplicial category of ordinal thickenings. -/
@[expose] def ordinals : SimplexCategory ⥤ SCat.{u} where
  obj n := EnrichedCat.of SSet.{u} (SimplicialThickening (Index n.len))
  map f := SimplicialThickening.functor f.toOrderHom.uliftMap
  map_id n := SimplicialThickening.functor_id (Index n.len)
  map_comp f g := SimplicialThickening.functor_comp f.toOrderHom.uliftMap g.toOrderHom.uliftMap

/-- Evaluation of simplicial sets on the ordinal of length d. -/
abbrev ev (d : ℕ) : SSet.{u} ⥤ Type u :=
  (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋d⦌)

-- Evaluation respects the pointwise tensor and unit on the nose.
local instance (d : ℕ) : (ev.{u} d).LaxMonoidal where
  ε := 𝟙 _
  μ _ _ := 𝟙 _
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  associativity _ _ _ := rfl
  left_unitality _ := rfl
  right_unitality _ := rfl

/-- The ordinary category of d-simplices of enriched Homs. -/
abbrev cat (d : ℕ) (A : SCat.{u}) : Cat.{u,u} :=
  letI : Category.{u} A := categoryOfEnrichedCategoryType (TransportEnrichment (ev.{u} d) A)
  Cat.of A

/-- Evaluate the enrichment in one degree and use the resulting type-enriched
category as an ordinary category. -/
@[expose] def degree (d : ℕ) : SCat.{u} ⥤ Cat.{u,u} where
  obj := cat d
  map {A B} F := (show cat d A ⥤ cat d B from
    { obj := F.obj
      map := fun {x y} b ↦ (F.map x y).app (op ⦋d⦌) b
      map_id := fun x ↦ congrArg (fun g ↦ g.app (op ⦋d⦌) PUnit.unit) (F.map_id x)
      map_comp := fun {x y z} a b ↦
        congrArg (fun g ↦ g.app (op ⦋d⦌) (a, b)) (F.map_comp x y z)
    }).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

variable {n m d d' : ℕ}

private abbrev atDeg {A B : SCat.{u}} (G : A ⟶ B) (d : ℕ) :=
  ((degree d).map G).toFunctor

private def restrict (A : SCat.{u}) (α : ⦋d'⦌ ⟶ ⦋d⦌) :
    (degree d).obj A ⥤ (degree d').obj A where
  obj x := x
  map {x y} := ((show A from x) ⟶[SSet.{u}] (show A from y)).map α.op
  map_id x := ((eId SSet.{u} (show A from x)).naturality_apply α.op PUnit.unit).symm
  map_comp {x y z} a b := ((eComp SSet.{u} (show A from x) (show A from y)
    (show A from z)).naturality_apply α.op ⟨a, b⟩).symm

private theorem restrict_naturality {A B : SCat.{u}} (F : A ⟶ B) (α : ⦋d'⦌ ⟶ ⦋d⦌) :
    atDeg F d ⋙ restrict B α = restrict A α ⋙ atDeg F d' := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro x y a
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  exact ((F.map x y).naturality_apply α.op a).symm

/-- Preservation of the defining pushout in each degree, before any
change of coordinates on the span. -/
@[expose] def Preserves (R : SSet.{u} ⥤ SCat.{u}) : Prop :=
  ∀ n d : ℕ, PreservesColimit (span (simplicialJoinInl (Δ[n] : SSet.{u}) Δ[0])
    (SSet.stdSimplex.isTerminalObj₀.from Δ[n])) (R ⋙ degree d)

-- Compute the mixed presentation in the thickening. Using the explicit
-- order embedding makes the endpoints in the path formula definitional.
private abbrev X (n d : ℕ) := (degree d).obj (ordinals.{u}.obj ⦋n⦌)
private abbrev D (n d : ℕ) := X.{u} (n + 1) d
private abbrev first {n : ℕ} (d : ℕ) (i : Fin (n + 1)) : D.{u} n d := pt i
private abbrev finalPoint (n d : ℕ) : D.{u} n d := tip n
private abbrev M (n d : ℕ) := (subdivisionCollapseQuotient.{u}.obj ⦋n⦌) _⦋d⦌
private abbrev β {n : ℕ} (d : ℕ) (i : Fin (n + 1)) :
    (first.{u} d i ⟶ finalPoint n d) → M.{u} n d :=
  fun b ↦ (toQuotient i).app (op ⦋d⦌) b

private abbrev inc (n : ℕ) : ⦋n⦌ ⟶ ⦋n + 1⦌ :=
  SimplexCategory.mkHom ⟨Fin.castSucc, fun _ _ h ↦ h⟩

private theorem inc_eq (n : ℕ) : inc n = inl' ⦋n⦌ ⦋0⦌ := by
  rw [SimplexCategory.Hom.ext_iff, OrderHom.ext_iff]
  funext i
  exact (inl'_eval _ _ i).symm

private abbrev J (n d : ℕ) : X.{u} n d ⥤ D n d :=
  atDeg (ordinals.map (inc n)) d
private abbrev K (n d : ℕ) : X.{u} n d ⥤ X 0 d :=
  atDeg (ordinals.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)) d

private abbrev idx (x : X.{u} n d) : Fin (n + 1) :=
  (show SimplicialThickening (Index.{u} n) from x).as.down
private abbrev ofIdx (d : ℕ) (i : Fin (n + 1)) : X.{u} n d :=
  SimplicialThickening.mk (ULift.up i)
private abbrev classes (n d : ℕ) (x : X.{u} n d) :
    ((J n d).obj x ⟶ finalPoint n d) → M.{u} n d := β d (idx x)

private theorem all_endo (x : X.{u} n d) : Subsingleton (x ⟶ x) := by
  refine ⟨fun a b ↦ ?_⟩
  exact nerve.ext_of_isThin (C := SimplicialThickening.Path
    (ULift.up (idx x)) (ULift.up (idx x))) (funext fun i ↦ Subsingleton.elim _ _)

private theorem block (n d : ℕ) : Block (J.{u} n d) (finalPoint n d) where
  cover := by
    constructor
    · rintro (x | x) (y | y) h
      · have e := Fin.castSucc_injective _ (show (idx x).castSucc = (idx y).castSucc from
          congrArg (idx (n := n + 1) (d := d)) h)
        exact congrArg (fun i ↦ Sum.inl (ofIdx d i)) e
      · exact ((idx x).castSucc_lt_last.ne (congrArg (idx (n := n + 1) (d := d)) h)).elim
      · exact ((idx y).castSucc_lt_last.ne' (congrArg (idx (n := n + 1) (d := d)) h)).elim
      · exact congrArg Sum.inr (Subsingleton.elim _ _)
    · intro x
      suffices ∀ i : Fin (n + 2), ∃ a : X.{u} n d ⊕ Unit,
          Sum.elim (J n d).obj (fun _ : Unit ↦ finalPoint n d) a = ofIdx d i from this (idx x)
      intro i
      refine Fin.lastCases ?_ (fun i ↦ ?_) i
      · exact ⟨.inr (), rfl⟩
      · exact ⟨.inl (ofIdx d i), rfl⟩
  back x a := by
    let p : (tip.{u} n ⟶[SSet.{u}] pt (idx x)) _⦋d⦌ := a
    have bad : (tip.{u} n).as ≤ (pt.{u} (idx x)).as := SimplicialThickening.Path.le (p.obj 0)
    exact (idx x).castSucc_lt_last.not_ge bad
  endo := all_endo _

private theorem presentation (n d : ℕ) :
    Presentation (j := J.{u} n d) (t := finalPoint n d) (classes n d) where
  compat _ _ a b := precomp_class a b
  onto m := by
    obtain ⟨b, e⟩ := surjective_zero.{u} n d m
    exact ⟨ofIdx d 0, b, e⟩
  desc Z φ hφ := by
    let ψ (i : Fin (n + 1)) := φ (ofIdx d i)
    obtain ⟨g, hg, _⟩ := existsUnique_degree (n := n) (d := d) (φ := ψ)
      (fun j i a b ↦ hφ (ofIdx d j) (ofIdx d i) a b)
    exact ⟨g, fun i b ↦ hg (idx i) b⟩

private theorem full (n d : ℕ) : (J.{u} n d).Full := by
  let f : Index.{u} n →o Index.{u} (n + 1) := (inc n).toOrderHom.uliftMap
  have hf : StrictMono f := fun _ _ h ↦ h
  have hc : Set.OrdConnected (Set.range f) := by
    constructor
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ z hz
    have h : z.down.val < n + 1 :=
      lt_of_le_of_lt (show z.down.val ≤ y.down.val from hz.2) y.down.isLt
    exact ⟨⟨⟨_, h⟩⟩, rfl⟩
  constructor
  intro x y a
  let g := (SimplicialThickening.functor f).map x y
  have : IsIso g := isIso_simplicialThickening_map f hf hc _ _
  exact (epi_iff_surjective (g.app (op ⦋d⦌))).mp inferInstance a

private theorem transport_map {A B : SCat.{u}} (F : A ⟶ B)
    {d : ℕ} {a b : A} {a' b' : B} (ha : F.obj a = a') (hb : F.obj b = b')
    (p : (a ⟶[SSet.{u}] b) _⦋d⦌) :
    (homMap F ha hb).app (op ⦋d⦌) p =
      (show (show (degree d).obj B from a') ⟶ (show (degree d).obj B from b') from
        eqToHom ha.symm ≫ (atDeg F d).map p ≫ eqToHom hb) := by
  subst a' b'
  simp only [homMap, eqToHom_refl, Category.comp_id]
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

private theorem map_class (f : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n + 1))
    (b : first.{u} d i ⟶ finalPoint n d) :
    let F := atDeg (ordinals.{u}.map (coneMap f)) d
    let e : F.obj (first d i) = first d (f.toOrderHom i) := thickeningMap_pt f i
    let h : F.obj (finalPoint n d) = finalPoint m d := thickeningMap_tip f
    β d (f.toOrderHom i) (eqToHom e.symm ≫ F.map b ≫ eqToHom h) =
      (subdivisionCollapseQuotient.map f).app (op ⦋d⦌) (β d i b) := by
  dsimp only
  have ht := transport_map (d := d) (ordinals.{u}.map (coneMap f))
    (thickeningMap_pt f i) (thickeningMap_tip f) b
  refine (congrArg (β d (f.toOrderHom i)) ht.symm).trans ?_
  exact congrArg (fun g :
      (pt.{u} i ⟶[SSet.{u}] tip n) ⟶ subdivisionCollapseQuotient.obj ⦋m⦌ ↦
    g.app (op ⦋d⦌) b) (toQuotient_naturality f i)

variable {R : SSet.{u} ⥤ SCat.{u}} (v : R ⋙ objects ≅ vertices)
  (e : SSet.stdSimplex ⋙ R ≅ ordinals) (h : Preserves R)

private abbrev left (n d : ℕ) := atDeg (coneLeg e n) d
private abbrev point (n d : ℕ) := atDeg (pointLeg e n) d

include h in
private theorem square (n d : ℕ) :
    IsPushout (J n d).toCatHom (K n d).toCatHom
      (left e n d).toCatHom (point e n d).toCatHom := by
  let := h n d
  let e' : SSet.stdSimplex ⋙ R ⋙ degree d ≅ ordinals ⋙ degree d :=
    (CategoryTheory.Functor.associator _ _ _).symm ≪≫
      CategoryTheory.Functor.isoWhiskerRight e (degree d)
  have hp := RightMappingWeightPushout.isPushout e' n
  rw [← inc_eq] at hp
  have eqL : coneLeg e' n = (degree d).map (coneLeg e n) := by
    simp only [coneLeg, CategoryTheory.Functor.map_comp, e', Iso.trans_inv, NatTrans.comp_app,
      CategoryTheory.Functor.isoWhiskerRight_inv, CategoryTheory.Functor.whiskerRight_app,
      Iso.symm_inv, CategoryTheory.Functor.associator_hom_app, Category.comp_id]
    rfl
  have eqP : pointLeg e' n = (degree d).map (pointLeg e n) := by
    simp only [pointLeg, CategoryTheory.Functor.map_comp, e', Iso.trans_inv, NatTrans.comp_app,
      CategoryTheory.Functor.isoWhiskerRight_inv, CategoryTheory.Functor.whiskerRight_app,
      Iso.symm_inv, CategoryTheory.Functor.associator_hom_app, Category.comp_id]
    rfl
  rw [eqL, eqP] at hp
  exact hp

private theorem mark_vertex {Y : SSet.{u}} (f : Δ[0] ⟶ Y) :
    (R.map f).obj (vertex R v (SSet.yonedaEquiv (𝟙 Δ[0]))) =
      vertex R v (SSet.yonedaEquiv f) := by
  rw [vertex_map, ← SSet.yonedaEquiv_comp, Category.id_comp]

private theorem point_obj (n d : ℕ) :
    (point e n d).obj (ofIdx d 0) = vertex R v (RightMappingComparison.source ⦋n⦌) := by
  refine Eq.trans ?_ (mark_vertex v (rightMappingWeightSource.app ⦋n⦌))
  rw [← RightMappingWeightPushout.source e]
  apply congrArg (pointLeg e n).obj
  exact congrArg (ofIdx d) (Subsingleton.elim (α := Fin 1) _ _)

private theorem tip_obj (n d : ℕ) :
    (left e n d).obj (finalPoint n d) = vertex R v (RightMappingComparison.target ⦋n⦌) := by
  refine Eq.trans ?_ (mark_vertex v (rightMappingWeightTarget.app ⦋n⦌))
  rw [← RightMappingWeightPushout.target e]
  apply congrArg (coneLeg e n).obj
  let x := vertex R v (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
  let i := ((e.hom.app ⦋0⦌).obj x).as.down
  have he : Fin.last (n + 1) = (inr' ⦋n⦌ ⦋0⦌).toOrderHom i := by
    rw [inr'_eval]
    apply Fin.ext
    simp
  exact congrArg (ofIdx d) he

-- Use the actual marked vertices already at the level of the ordinary
-- identification. This makes the two naturality statements act on Q itself.
private def describe (n d : ℕ) :
    Description (j := J n d) (t := finalPoint n d) (classes n d) (left e n d)
      (vertex R v (RightMappingComparison.source ⦋n⦌))
      (vertex R v (RightMappingComparison.target ⦋n⦌)) := by
  have : Subsingleton (X.{u} 0 d) :=
    ⟨fun x y ↦ congrArg (ofIdx d) (Subsingleton.elim (α := Fin 1) (idx x) (idx y))⟩
  have : ∀ x : X.{u} 0 d, Subsingleton (x ⟶ x) := all_endo
  have := full.{u} n d
  erw [← point_obj v e n d, ← tip_obj v e n d]
  exact describeIsPushout (block n d) (presentation n d) (ofIdx d 0) (square e h n d)

private def identify (n d : ℕ) :
    Identification (j := J n d) (t := finalPoint n d) (classes n d) (left e n d)
      (vertex R v (RightMappingComparison.source ⦋n⦌))
      (vertex R v (RightMappingComparison.target ⦋n⦌)) :=
  (describe v e h n d).toIdentification

private abbrev Q (n d : ℕ) := ((rightMappingCoherentWeight R v).obj ⦋n⦌) _⦋d⦌

private def component (n d : ℕ) : Q v n d ≃ M n d :=
  (identify v e h n d).equiv

private theorem restriction (α : ⦋d'⦌ ⟶ ⦋d⦌) (a : Q v n d) :
    component v e h n d' (((rightMappingCoherentWeight R v).obj ⦋n⦌).map α.op a) =
      (subdivisionCollapseQuotient.obj ⦋n⦌).map α.op (component v e h n d a) := by
  have hb (i : X.{u} n d) (b : (J n d).obj i ⟶ finalPoint n d) :
      classes n d' (ofIdx d' (idx i))
        (𝟙 (first d' (idx i)) ≫ (restrict (ordinals.obj ⦋n + 1⦌) α).map b ≫
          𝟙 (finalPoint n d')) =
      (subdivisionCollapseQuotient.obj ⦋n⦌).map α.op (classes n d i b) := by
    erw [Category.id_comp, Category.comp_id]
    exact (toQuotient (idx i)).naturality_apply α.op b
  have ha := (identify v e h n d).naturality (identify v e h n d') (presentation n d)
    (restrict (ordinals.obj ⦋n + 1⦌) α) (fun i ↦ ofIdx d' (idx i)) (fun _ ↦ rfl) rfl
    ((subdivisionCollapseQuotient.obj ⦋n⦌).map α.op) hb
    (restrict (R.obj (rightMappingWeight.obj ⦋n⦌)) α)
    (restrict_naturality (coneLeg e n) α) rfl rfl a
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id] at ha
  exact ha

private theorem operator (f : ⦋n⦌ ⟶ ⦋m⦌) (a : Q v n d) :
    component v e h m d (((rightMappingCoherentWeight R v).map f).app (op ⦋d⦌) a) =
      (subdivisionCollapseQuotient.map f).app (op ⦋d⦌) (component v e h n d a) := by
  let G := R.map (rightMappingWeight.map f)
  have hx : G.obj (vertex R v (RightMappingComparison.source ⦋n⦌)) =
      vertex R v (RightMappingComparison.source ⦋m⦌) :=
    (vertex_map R v (rightMappingWeight.map f) _).trans (congrArg (vertex R v) (map_source f))
  have hy : G.obj (vertex R v (RightMappingComparison.target ⦋n⦌)) =
      vertex R v (RightMappingComparison.target ⦋m⦌) :=
    (vertex_map R v (rightMappingWeight.map f) _).trans (congrArg (vertex R v) (map_target f))
  have hG : left e n d ⋙ atDeg G d = atDeg (ordinals.map (coneMap f)) d ⋙ left e m d :=
    congrArg (fun g ↦ atDeg g d) (coneLeg_naturality e f)
  change component v e h m d ((homMap G hx hy).app (op ⦋d⦌) a) = _
  refine (congrArg (component v e h m d) (transport_map (d := d) G hx hy a)).trans ?_
  exact (identify v e h n d).naturality (identify v e h m d) (presentation n d)
    (atDeg (ordinals.map (coneMap f)) d) (fun i ↦ ofIdx d (f.toOrderHom (idx i)))
    (fun i ↦ thickeningMap_pt f (idx i)) (thickeningMap_tip f)
    ((subdivisionCollapseQuotient.map f).app (op ⦋d⦌))
    (fun i b ↦ map_class f (idx i) b) (atDeg G d) hG hx hy a

private def simplexIso (n : ℕ) :
    (rightMappingCoherentWeight R v).obj ⦋n⦌ ≅ subdivisionCollapseQuotient.obj ⦋n⦌ :=
  NatIso.ofComponents (fun k ↦ (component v e h n k.unop.len).toIso) (by
    intro i j α
    apply ConcreteCategory.hom_ext
    exact fun a ↦ restriction v e h (n := n) α.unop a)

/-- The cone leg takes every object of the initial block to the marked source. -/
theorem coneLeg_obj_pt (i : Fin (n + 1)) :
    (coneLeg e n).obj (pt i) = vertex R v (RightMappingComparison.source ⦋n⦌) := by
  have hh := (RightMappingWeightPushout.isPushout (R := 𝟭 SSet.{u})
    (CategoryTheory.Functor.rightUnitor SSet.stdSimplex) n).w
  have he : ordinals.map (inc n) ≫ coneLeg e n =
      ordinals.map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) ≫ pointLeg e n := by
    rw [inc_eq, coneLeg, pointLeg, ← Category.assoc, ← Category.assoc (ordinals.map _)]
    erw [e.inv.naturality, e.inv.naturality, CategoryTheory.Functor.comp_map,
      CategoryTheory.Functor.comp_map, Category.assoc, Category.assoc,
      ← R.map_comp, ← R.map_comp, ← R.map_comp]
    exact congrArg (fun g ↦ e.inv.app ⦋n⦌ ≫ R.map g) (by
      simp [coneLeg, pointLeg] at hh
      exact hh)
  exact (congrArg (fun F ↦ F.obj (ofIdx 0 i)) he).trans (point_obj v e n 0)

/-- The cone leg takes the extra object to the marked target. -/
theorem coneLeg_obj_tip (n : ℕ) :
    (coneLeg e n).obj (tip n) = vertex R v (RightMappingComparison.target ⦋n⦌) :=
  tip_obj v e n 0

end CoherentWeight

open CoherentWeight

variable {R : SSet.{u} ⥤ SCat.{u}} (v : R ⋙ objects ≅ vertices)
  (e : SSet.stdSimplex ⋙ R ≅ ordinals) (h : Preserves R)

include e h in
/-- The actual marked vertices of the realized collapsed cone exhaust its
objects, have only identity endomorphisms and admit no reverse morphisms. -/
theorem rightMappingCoherentMarkedShape (n : ℕ) :
    EnrichedMarkedShape (A := R.obj (rightMappingWeight.obj ⦋n⦌))
      (vertex R v (RightMappingComparison.source ⦋n⦌))
      (vertex R v (RightMappingComparison.target ⦋n⦌)) where
  distinct := (describe v e h n 0).shape.distinct
  cover := (describe v e h n 0).shape.cover
  endo z d := (describe v e h n d).shape.endo z
  back d := (describe v e h n d).shape.back

/-- The coherent forward Hom weight is naturally isomorphic to the quotient
of subdivision, for a realization preserving the defining pushouts in each
degree and agreeing with ordinal thickening on the standard simplices. -/
def rightMappingCoherentWeightIso :
    rightMappingCoherentWeight R v ≅ subdivisionCollapseQuotient :=
  NatIso.ofComponents (fun n ↦ simplexIso v e h n.len) (by
    intro n m f
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    exact fun a ↦ operator v e h (d := d.unop.len) f a)

/-- On the realized image of a mixed path, the weight isomorphism deletes
the tip and takes its subdivision class. Both endpoint transports are explicit. -/
theorem rightMappingCoherentWeightIso_mixed {n : ℕ} (i : Fin (n + 1)) :
    homMap (coneLeg e n) (coneLeg_obj_pt v e i) (coneLeg_obj_tip v e n) ≫
      (rightMappingCoherentWeightIso v e h).hom.app ⦋n⦌ = toQuotient i := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro b
  refine (congrArg (component v e h n d.unop.len)
    (transport_map (d := d.unop.len) (coneLeg e n)
      (coneLeg_obj_pt v e i) (coneLeg_obj_tip v e n) b)).trans ?_
  exact (identify v e h n d.unop.len).mixed (ofIdx d.unop.len i) b

end
end LeanFormalizations.Quasicategories
