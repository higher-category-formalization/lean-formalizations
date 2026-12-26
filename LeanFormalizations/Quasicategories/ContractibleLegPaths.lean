module

public import LeanFormalizations.Quasicategories.BasedKanMappingLoops
public import LeanFormalizations.Quasicategories.SimplicialMappingPathComparison
public import LeanFormalizations.Quasicategories.KanPullbackCospans
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderComparison

/-!
# Paths between the images of points in two contractible total spaces

For a Kan fibration p and a second map q, choose points x and y in their
domains. Keep paths starting at x and ending over q(y). The endpoint and y
give a strict point of the pullback. Applying p gives a path from p(x) to
q(y). The second comparison is a trivial fibration. When both total spaces
are contractible Kan complexes and the base is Kan, the first comparison
is a simplicial homotopy equivalence as well.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalClosed MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe v

namespace LeanFormalizations.Quasicategories.ContractibleLegPaths

noncomputable section

variable {A B M A' B' M' : SSet.{v}}

/-- The constant point used to impose a strict endpoint. -/
abbrev pt {X : SSet.{v}} (a : X _⦋0⦌) : Δ[0] ⟶ X := SSet.const a

variable (p : A ⟶ M) (q : B ⟶ M) (x : A _⦋0⦌) (y : B _⦋0⦌)

open SimplicialMappingPath in
private abbrev sq : Arrow.mk (pt x) ⟶ Arrow.mk (pt (p.app _ x)) :=
  Arrow.homMk (𝟙 _) p (by simp [pt])

/-- Apply a simplicial map to a path with a specified source. -/
def push : fixedSourceArrows x ⟶ fixedSourceArrows (p.app _ x) :=
  by simpa only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, fixedSourceArrows,
      SimplicialMappingPath.obj, pt] using SimplicialMappingPath.map (sq p x)

@[reassoc] theorem push_inclusion :
    push p x ≫ fixedSourceArrowsInclusion (p.app _ x) =
      fixedSourceArrowsInclusion x ≫ (ihom Δ[1]).map p :=
  by
    have h := SimplicialMappingPath.map_path (sq p x)
    dsimp only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, sq, Arrow.homMk_right] at h
    exact h

@[reassoc] theorem push_target :
    push p x ≫ fixedSourceArrowsTarget (p.app _ x) = fixedSourceArrowsTarget x ≫ p :=
  by rw [fixedSourceArrowsTarget, push_inclusion_assoc, arrowEndpoint_postcomp,
    fixedSourceArrowsTarget, Category.assoc]

open SimplicialMappingPath in
theorem rlp_push [Fibration p] : (monomorphisms SSet.{v}).rlp (push p x) := by
  let a := sq p x
  have : Fibration a.right := ‹Fibration p›
  have : IsIso a.left := inferInstanceAs (IsIso (𝟙 (Δ[0] : SSet.{v})))
  have h : (monomorphisms SSet.{v}).rlp (SimplicialMappingPath.map a) := by
    rw [← sourceComparison_fst]
    exact (monomorphisms _).rlp.comp_mem _ _ (sourceComparison_rlp a) (rlp_of_isIso _ _)
  dsimp only [a, Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom] at h
  exact h

/-- Paths beginning at x whose endpoint lies over q(y). -/
abbrev lifts := pullback (fixedSourceArrowsTarget x ≫ p) (pt (q.app _ y))

/-- Forget only the condition on the endpoint. -/
abbrev lifted := pullback.fst (fixedSourceArrowsTarget x ≫ p) (pt (q.app _ y))

/-- Evaluate the first path at its target, keeping the second point fixed. -/
def toJoint : lifts p q x y ⟶ pullback p q :=
  pullback.map _ _ _ _ (fixedSourceArrowsTarget x) (pt y) (𝟙 M)
    (Category.comp_id _) (by simp [pt])

@[reassoc] theorem toJoint_fst :
    toJoint p q x y ≫ pullback.fst p q = lifted p q x y ≫ fixedSourceArrowsTarget x := by
  simp [toJoint, pullback.map, lifted]

@[reassoc] theorem toJoint_snd :
    toJoint p q x y ≫ pullback.snd p q = SSet.const y := by
  simp [toJoint, pullback.map, pt]

private def forgetLift :
    lifts p q x y ⟶ pullback (fixedSourceArrowsTarget (p.app _ x)) (pt (q.app _ y)) :=
  pullback.lift (lifted p q x y ≫ push p x) (pullback.snd _ _) (by
    rw [Category.assoc, push_target, lifted, pullback.condition])

/-- Remember the entire projected path, with both endpoints fixed. -/
def toPath : lifts p q x y ⟶ cylinderMappingFiber (p.app _ x) (q.app _ y) :=
  forgetLift p q x y ≫ (fixedSourceTargetFiberIso _ _).hom

/-- The actual path of projected points on an arbitrary simplicial parameter. -/
theorem toPath_val {K : SSet.{v}} (a : K ⟶ lifts p q x y) :
    (cylinderMappingFiberHomEquiv _ _ (a ≫ toPath p q x y)).val =
      (fixedSourceArrowsHomEquiv x (a ≫ lifted p q x y)).val ≫ p := by
  rw [toPath, ← Category.assoc, fixedSourceTargetFiberIso_computation, Category.assoc,
    forgetLift, pullback.lift_fst, fixedSourceArrowsHomEquiv_uncurry,
    fixedSourceArrowsHomEquiv_uncurry, Category.assoc, Category.assoc, push_inclusion,
    ← Category.assoc, ← Category.assoc, uncurry_natural_right]

/-- The lifts of the whole projected path form a trivial fibration. -/
theorem rlp_toPath [Fibration p] : (monomorphisms SSet.{v}).rlp (toPath p q x y) := by
  let r := fixedSourceArrowsTarget (p.app _ x)
  let b := pt (q.app _ y)
  let c := fixedSourceArrowsTarget x ≫ p
  have h : IsPullback (lifted p q x y) (forgetLift p q x y ≫ pullback.snd r b)
      (push p x ≫ r) b := by
    rw [show push p x ≫ r = c from push_target _ _,
      show forgetLift p q x y ≫ pullback.snd r b = pullback.snd c b from pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  have h' := h.of_bot (v₁₂ := push p x) (v₂₂ := r) (v₁₁ := forgetLift p q x y)
    (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback r b)
  exact (monomorphisms _).rlp.comp_mem _ _
    ((monomorphisms _).rlp.of_isPullback h' (rlp_push p x)) (rlp_of_isIso _ _)

theorem inverse_toPath [Fibration p] :
    HasSimplicialHomotopyInverse (toPath p q x y) :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_toPath p q x y)

section Kan

variable [A.KanComplex] [M.KanComplex] [Fibration p]

local instance : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint

omit [M.KanComplex] in
theorem kan_lifts : (lifts p q x y).KanComplex := by
  let := pullback_fibration_of_fixedSourceTarget x
  let := kanFibration_pullback_snd (fixedSourceArrowsTarget x ≫ p) (pt (q.app _ y))
  exact isFibrant_of_fibration
    (pullback.snd (fixedSourceArrowsTarget x ≫ p) (pt (q.app _ y)))

/-- The two legs can be different. Only p needs to be a fibration. -/
theorem inverse_toJoint [B.KanComplex]
    (ha : HasSimplicialHomotopyInverse (terminal.from A))
    (hb : HasSimplicialHomotopyInverse (terminal.from B)) :
    HasSimplicialHomotopyInverse (toJoint p q x y) := by
  let := pullback_fibration_of_fixedSourceTarget x
  let : (fixedSourceArrows x).KanComplex := isFibrant_of_fibration (fixedSourceArrowsTarget x)
  have h := homotopyInverse_of_terminal_comparison (fixedSourceArrowsTarget x)
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (rlp_monomorphisms_fixedSourceArrows_terminal x)) ha
  have hM : HasSimplicialHomotopyInverse (𝟙 M) :=
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_of_isIso _ _)
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    (p := fixedSourceArrowsTarget x ≫ p) (p' := p) (t := pt (q.app _ y)) (t' := q)
    (pt y) (fixedSourceArrowsTarget x) (𝟙 M) (by simp [pt]) (Category.comp_id _).symm
    (homotopyInverse_of_terminal_point y hb) h hM

end Kan

section Naturality

variable (p' : A' ⟶ M') (q' : B' ⟶ M')
    (u : A ⟶ A') (v' : B ⟶ B') (w : M ⟶ M')
    (hu : p ≫ w = u ≫ p') (hv : q ≫ w = v' ≫ q')

local notation "x'" => u.app (Opposite.op ⦋0⦌) x
local notation "y'" => v'.app (Opposite.op ⦋0⦌) y

/-- Change the entire cospan, transporting the two specified points. -/
def map (hu : p ≫ w = u ≫ p') (hv : q ≫ w = v' ≫ q') :
    lifts p q x y ⟶ lifts p' q' x' y' :=
  pullback.map _ _ _ _ (push u x) (𝟙 _) w
    (by rw [Category.assoc, hu, push_target_assoc])
    (by
      simp only [pt, const_comp, Category.id_comp]
      exact congrArg pt (ConcreteCategory.congr_hom (NatTrans.congr_app hv _) y))

local notation "k" => map p q x y p' q' u v' w hu hv

@[reassoc] theorem map_lifted :
    k ≫ lifted p' q' x' y' = lifted p q x y ≫ push u x :=
  pullback.lift_fst _ _ _

/-- The span commutes strictly on the pullback side. -/
theorem map_toJoint :
    k ≫ toJoint p' q' x' y' =
      toJoint p q x y ≫ pullback.map p q p' q' u v' w hu hv := by
  apply pullback.hom_ext
  · rw [Category.assoc, toJoint_fst, map_lifted_assoc, push_target, Category.assoc,
      pullback.map, pullback.lift_fst, toJoint_fst_assoc]
  · rw [Category.assoc, toJoint_snd, comp_const, Category.assoc,
      pullback.map, pullback.lift_snd, toJoint_snd_assoc, const_comp]

/-- On the path side the comparison postcomposes the whole cylinder.
The vertex transports are built into the two fixed fibers. -/
theorem map_toPath {K : SSet.{v}} (a : K ⟶ lifts p q x y) :
    (cylinderMappingFiberHomEquiv _ _ ((a ≫ k) ≫ toPath p' q' x' y')).val =
      (cylinderMappingFiberHomEquiv _ _ (a ≫ toPath p q x y)).val ≫ w := by
  rw [toPath_val, toPath_val, Category.assoc, map_lifted,
    fixedSourceArrowsHomEquiv_uncurry, fixedSourceArrowsHomEquiv_uncurry,
    Category.assoc, Category.assoc, push_inclusion, ← Category.assoc, ← Category.assoc,
    uncurry_natural_right, Category.assoc, Category.assoc, Category.assoc, hu]

end Naturality

end

end LeanFormalizations.Quasicategories.ContractibleLegPaths
