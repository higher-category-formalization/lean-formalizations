module

public import LeanFormalizations.InfinityCosmos.ForgetFaceTrace
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import all LeanFormalizations.InfinityCosmos.JointTetrahedronSpaces

/-!
# Reversing the direction of the joint adjunction trace

The [source orientation](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1600#issuecomment-8084704352)
runs from the ω face to the τ face in the common-face description,
and the other way in (11.15). On the external Kan spaces, exchanging
the two tetrahedra induces path inversion. Use the division witness
with constant numerator. This keeps both the parameter and the
relative triangle space unchanged. Identification with specified
transpose homotopies requires a separate comparison.
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory (lift lift_fst lift_snd fst snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.Quasicategories.JointTetrahedron

open PathsToFiber ContractibleLegPaths PrescribedTriangle

noncomputable section

variable {K L Q R : SSet.{v}} {b : (∂Δ[2] : SSet) ⟶ Q}
    (s t : Side b) (x : (extensions s) _⦋0⦌) (y : (extensions t) _⦋0⦌)

/-- Strict exchange of the two tetrahedra with the same 013 face. -/
abbrev exchange : joint s t ≅ joint t s := pullbackSymmetry (missing s) (missing t)

@[reassoc] theorem exchange_first : (exchange s t).hom ≫ first t s = second s t :=
  pullbackSymmetry_hom_comp_fst _ _

@[reassoc] theorem exchange_second : (exchange s t).hom ≫ second t s = first s t :=
  pullbackSymmetry_hom_comp_snd _ _

theorem exchange_common : (exchange s t).hom ≫ common t s = common s t := by
  rw [common, exchange_second_assoc, ← common_first]

local notation "z" => NatTrans.app (missing t) (Opposite.op ⦋0⦌) y

/-- A constant path at y over its own 013 face. -/
private def stationary (K : SSet.{v}) : K ⟶ obj (missing t) z y := by
  let e : K ⟶ fixedSourceArrows y := (fixedSourceArrowsHomEquiv y).symm
    ⟨SSet.const y, comp_const _ _⟩
  have he : e ≫ fixedSourceArrowsTarget y = SSet.const y := by
    rw [← fixedSourceArrowsHomEquiv_target]
    simp only [e, Equiv.apply_symm_apply, comp_const]
  refine pullback.lift e (stdSimplex.isTerminalObj₀.from K) ?_
  rw [← Category.assoc, he]
  simp [pt]

private theorem stationary_run (K : SSet.{v}) :
    PathDivision.run (missing t) z y (stationary t y K) = SSet.const y := by
  rw [PathDivision.run, stationary, path, lifted, pullback.lift_fst, Equiv.apply_symm_apply]

private theorem stationary_end (K : SSet.{v}) :
    stationary t y K ≫ PathsToFiber.eval (missing t) z y ≫ oneIncl t z = SSet.const y := by
  rw [oneIncl, ← PathDivision.run_end, stationary_run, comp_const]

/-- The original lift ends over z, so it is the second coordinate
in the reversed division with first coordinate stationary at y. -/
private abbrev reverseInput (a : K ⟶ connecting s t x y) :
    K ⟶ liftedPair t s z y x :=
  lift (stationary t y K) a

private theorem reverseInput_endpoint (a : K ⟶ connecting s t x y) :
    reverseInput s t x y a ≫ atFace t s z y x ≫ forgetFace t s z =
      a ≫ endpoint s t x y ≫ (exchange s t).hom := by
  apply pullback.hom_ext
  · change _ ≫ first t s = _ ≫ first t s
    simp only [Category.assoc, atFace_first, exchange_first, reverseInput, endpoint, second,
      toJoint_snd, comp_const, CartesianMonoidalCategory.lift_fst_assoc, stationary_end]
  · change _ ≫ second t s = _ ≫ second t s
    simp only [Category.assoc, atFace_second, exchange_second, reverseInput, endpoint, first,
      toJoint_fst, CartesianMonoidalCategory.lift_snd_assoc, oneIncl, eval_incl]
    rfl

/-- H lies in the joint space in swapped order. D exhibits the new
trace (01) followed by the original trace (12) as constant (02). -/
structure Reverses (a : K ⟶ connecting s t x y) (r : K ⟶ connecting t s y x)
    (H : Δ[1] ⊗ K ⟶ joint t s) (D : Δ[2] ⊗ K ⟶ middle b) : Prop where
  start : leftCylinderEndpoint 0 K ≫ H = r ≫ endpoint t s y x
  finish : leftCylinderEndpoint 1 K ≫ H = a ≫ endpoint s t x y ≫ (exchange s t).hom
  edge01 : stdSimplex.δ (2 : Fin 3) ▷ K ≫ D =
    (cylinderMappingFiberHomEquiv _ _ (r ≫ trace t s y x)).val
  edge12 : stdSimplex.δ (0 : Fin 3) ▷ K ≫ D =
    (cylinderMappingFiberHomEquiv _ _ (a ≫ trace s t x y)).val
  edge02 : stdSimplex.δ (1 : Fin 3) ▷ K ≫ D = SSet.const z
  commonPath : H ≫ common t s = stdSimplex.δ (0 : Fin 3) ▷ K ≫ D

/-- Divide the stationary path at y by the given trace. The endpoint
homotopy compares the result with the literal interchange. -/
theorem reverse_family [Q.Quasicategory] (a : K ⟶ connecting s t x y) :
    ∃ r H D, Reverses s t x y a r H D := by
  obtain ⟨r, H, D, h⟩ := faceDivision t s z y x (reverseInput s t x y a)
  refine ⟨r, H, D, h.start, h.finish.trans (reverseInput_endpoint ..), h.edge01,
    ?_, ?_, h.commonPath⟩
  · rw [h.edge12, reverseInput, lift_snd, project_val, trace, toPath_val]
    rfl
  · rw [h.edge02, reverseInput, lift_fst, project_val]
    change PathDivision.run (missing t) z y (stationary t y K) ≫ missing t = _
    rw [stationary_run, SSet.const_comp]

variable {s t x y} {a : K ⟶ connecting s t x y} {r : K ⟶ connecting t s y x}
    {H : Δ[1] ⊗ K ⟶ joint t s} {D : Δ[2] ⊗ K ⟶ middle b}

theorem Reverses.reindex (h : Reverses s t x y a r H D) (j : L ⟶ K) :
    Reverses s t x y (j ≫ a) (j ≫ r) (Δ[1] ◁ j ≫ H) (Δ[2] ◁ j ≫ D) := by
  have he (i : Fin 2) : leftCylinderEndpoint i L ≫ Δ[1] ◁ j = j ≫ leftCylinderEndpoint i K := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  constructor
  · rw [← Category.assoc, he, Category.assoc, h.start, Category.assoc j]
  · rw [← Category.assoc, he, Category.assoc, h.finish, Category.assoc j]
  · rw [← whisker_exchange_assoc, h.edge01, Category.assoc j,
      cylinderMappingFiberHomEquiv_naturality _ _ j]
  · rw [← whisker_exchange_assoc, h.edge12, Category.assoc j,
      cylinderMappingFiberHomEquiv_naturality _ _ j]
  · rw [← whisker_exchange_assoc, h.edge02, comp_const]
  · rw [Category.assoc, h.commonPath, whisker_exchange_assoc]

/-- This is an ordinary simplicial homotopy, in the indicated direction. -/
theorem Reverses.homotopy (h : Reverses s t x y a r H D) :
    Nonempty (SSet.Homotopy (r ≫ endpoint t s y x)
      (a ≫ endpoint s t x y ≫ (exchange s t).hom)) := by
  refine ⟨⟨(β_ _ _).hom ≫ H, ?_, ?_, ?_⟩⟩
  · rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint, h.start]
    rfl
  · rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, h.finish]
    rfl
  · apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    rintro ⟨w, _⟩
    exact w.property.elim

open KanHomotopyCategory in
private theorem homotopy_transfer {U V : SSet.{v}} [U.KanComplex] [V.KanComplex]
    {f g : U ⟶ V} (h : Nonempty (SSet.Homotopy f g)) (hg : categoricalEquivalences g) :
    categoricalEquivalences f := by
  let A : KanHomotopyCategory.{v} := ⟨U, inferInstance⟩
  let B : KanHomotopyCategory.{v} := ⟨V, inferInstance⟩
  rw [categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan,
    ← isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A) (Y := B),
    (classOf_eq_iff_homotopy (X := A) (Y := B) f g).mpr h,
    isIso_classOf_iff_hasSimplicialHomotopyInverse]
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mp hg

/-- Both endpoints are equivalences, so the comparison over the
strict swap is an equivalence whenever the original parameter was. -/
theorem Reverses.inverse [Q.Quasicategory] [K.KanComplex]
    (h : Reverses s t x y a r H D) (ha : HasSimplicialHomotopyInverse a) :
    HasSimplicialHomotopyInverse r := by
  obtain ⟨hc, _, he, _⟩ := path_span s t x y
  obtain ⟨hc', _, he', _⟩ := path_span t s y x
  let := kan_joint s t
  let := kan_joint t s
  apply (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mp
  apply categoricalEquivalences.of_postcomp _ _
    ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr he')
  apply homotopy_transfer h.homotopy
  exact categoricalEquivalences.comp_mem _ _
    ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr ha)
    (categoricalEquivalences.comp_mem _ _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr he)
      (categoricalEquivalences.of_isIso _))

variable (s t x y)

/-- Reverse the whole span without requiring a point of either joint space. -/
theorem exchange_span [Q.Quasicategory] :
    ∃ r H D, Reverses s t x y (𝟙 _) r H D ∧ HasSimplicialHomotopyInverse r := by
  let := (path_span s t x y).1
  obtain ⟨r, H, D, h⟩ := reverse_family s t x y (𝟙 _)
  exact ⟨r, H, D, h, h.inverse ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan
    _).mp (categoricalEquivalences.id_mem _))⟩

/-- Choose a strict section of the trivial fibration onto the path
space, even if the two free faces are in different components. -/
private theorem section_trace [Q.Quasicategory] :
    ∃ a : paths s t x y ⟶ connecting s t x y, a ≫ trace s t x y = 𝟙 _ := by
  let := fibration_missing s
  have sq : CommSq (initial.to _) (initial.to _) (trace s t x y) (𝟙 _) :=
    ⟨initial.hom_ext _ _⟩
  obtain ⟨w⟩ := ((rlp_toPath (missing s) (missing t) x y (initial.to _) inferInstance).sq_hasLift
    sq).exists_lift
  exact ⟨w.l, w.fac_right⟩

/-- Inversion inside the original relative triangle space. The input
path is literally the 12 edge. The output map is a simplicial homotopy
equivalence, and the same triangle of paths compares the two spans. -/
theorem exchange_paths [Q.Quasicategory] :
    ∃ (a : paths s t x y ⟶ connecting s t x y) (r : paths s t x y ⟶ connecting t s y x),
      ∃ H D, a ≫ trace s t x y = 𝟙 _ ∧ Reverses s t x y a r H D ∧
        HasSimplicialHomotopyInverse (r ≫ trace t s y x) := by
  obtain ⟨hc, hp, _, ht⟩ := path_span s t x y
  obtain ⟨hc', hp', _, ht'⟩ := path_span t s y x
  obtain ⟨a, ha⟩ := section_trace s t x y
  obtain ⟨r, H, D, h⟩ := reverse_family s t x y a
  have he : categoricalEquivalences a := by
    apply categoricalEquivalences.of_postcomp _ _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr ht)
    rw [ha]
    exact categoricalEquivalences.id_mem _
  have hr := h.inverse ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mp he)
  refine ⟨a, r, H, D, ha, h, ?_⟩
  apply (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mp
  exact categoricalEquivalences.comp_mem _ _
    ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr hr)
    ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr ht')

variable (m : Q ⟶ R)

theorem exchange_post :
    (exchange s t).hom ≫ jointMap t s m =
      jointMap s t m ≫ (exchange (s.post m) (t.post m)).hom := by
  apply pullback.hom_ext
  · simp only [Category.assoc, exchange, jointMap, pullback.map, pullback.lift_fst,
      pullbackSymmetry_hom_comp_fst, pullback.lift_snd, pullbackSymmetry_hom_comp_fst_assoc]
  · simp only [Category.assoc, exchange, jointMap, pullback.map, pullback.lift_snd,
      pullbackSymmetry_hom_comp_snd, pullback.lift_fst, pullbackSymmetry_hom_comp_snd_assoc]

variable {s t x y}

local notation "x'" => NatTrans.app (postSide s m) (Opposite.op ⦋0⦌) x
local notation "y'" => NatTrans.app (postSide t m) (Opposite.op ⦋0⦌) y

/-- Transport the given reversal witness by postcomposition. -/
theorem Reverses.post (h : Reverses s t x y a r H D) :
    Reverses (s.post m) (t.post m) x' y' (a ≫ postConnecting s t x y m)
      (r ≫ postConnecting t s y x m) (H ≫ jointMap t s m) (D ≫ postMiddle m b) := by
  constructor
  · rw [← Category.assoc, h.start, Category.assoc, Category.assoc r, postConnecting_endpoint]
  · rw [← Category.assoc, h.finish, Category.assoc, Category.assoc, exchange_post,
      Category.assoc a, ← Category.assoc (postConnecting ..), postConnecting_endpoint,
      Category.assoc]
  · rw [← Category.assoc, h.edge01, postConnecting_trace]
  · rw [← Category.assoc, h.edge12, postConnecting_trace]
  · rw [← Category.assoc, h.edge02, SSet.const_comp]
    exact congrArg SSet.const (ConcreteCategory.congr_hom
      (NatTrans.congr_app (postSide_missing t m).symm _) y)
  · rw [Category.assoc, ← common_post, ← Category.assoc, h.commonPath, Category.assoc]


open KanHomotopyCategory in
private theorem cancel_endpoint {A B : SSet.{v}} [A.KanComplex] [B.KanComplex]
    (f : A ⟶ A) (g : A ⟶ B) (hg : HasSimplicialHomotopyInverse g)
    (h : Nonempty (SSet.Homotopy (f ≫ g) g)) :
    Nonempty (SSet.Homotopy f (𝟙 _)) := by
  let U : KanHomotopyCategory.{v} := ⟨A, inferInstance⟩
  let V : KanHomotopyCategory.{v} := ⟨B, inferInstance⟩
  let := (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := U) (Y := V) g).mpr hg
  apply (classOf_eq_iff_homotopy (X := U) (Y := U) _ _).mp
  apply (cancel_mono (classOf (X := U) (Y := V) g)).mp
  rw [classOf_id, Category.id_comp, ← classOf_comp]
  exact (classOf_eq_iff_homotopy _ _).mpr h

/-- Reversal in the other direction undoes any first reversal up
to simplicial homotopy. Neither choice must be made in terms of the other. -/
theorem Reverses.twice [Q.Quasicategory]
    {u : connecting s t x y ⟶ connecting t s y x}
    {v : connecting t s y x ⟶ connecting s t x y} {P T P' T'}
    (hu : Reverses s t x y (𝟙 _) u P T)
    (hv : Reverses t s y x (𝟙 _) v P' T') :
    Nonempty (SSet.Homotopy (u ≫ v) (𝟙 _)) := by
  let := kan_joint s t
  obtain ⟨hc, _, he, _⟩ := path_span s t x y
  apply cancel_endpoint _ _ he
  have h₁ := (hv.reindex u).homotopy
  rw [Category.comp_id] at h₁
  obtain ⟨h⟩ := hu.homotopy
  have h₂ := KanHomotopyCategory.homotopy_postcomp h (exchange t s).hom
  have hx : (exchange s t).hom ≫ (exchange t s).hom = 𝟙 _ := by
    apply pullback.hom_ext
    · change _ ≫ first s t = _ ≫ first s t
      rw [Category.assoc, exchange_first, exchange_second, Category.id_comp]
    · change _ ≫ second s t = _ ≫ second s t
      rw [Category.assoc, exchange_second, exchange_first, Category.id_comp]
  rw [Category.id_comp, Category.assoc, Category.assoc, hx, Category.comp_id] at h₂
  exact (equivalence_simplicialHomotopy _ _).trans h₁ h₂

end

end LeanFormalizations.Quasicategories.JointTetrahedron

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles

open SimplicialCategory HomotopyTwoCategory Quasicategories PrescribedTriangle JointTetrahedron

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {X Y : C} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
  [Quasicategory (sHom Y Y)]

local notation "O" => omega f g η ε α
local notation "T" => tau f g η ε β

/-- The two orders of the given horns yield inverse equivalences on
the middle objects of the path spans. Each direction comes with its
own literal triangle on the two traces and joint endpoint homotopy. -/
theorem reverse_trace (x : (extensions O) _⦋0⦌) (y : (extensions T) _⦋0⦌) :
    ∃ (u : connecting O T x y ⟶ connecting T O y x)
      (v : connecting T O y x ⟶ connecting O T x y), ∃ P D P' D',
      Reverses O T x y (𝟙 _) u P D ∧ Reverses T O y x (𝟙 _) v P' D' ∧
      Nonempty (SSet.Homotopy (u ≫ v) (𝟙 _)) ∧ Nonempty (SSet.Homotopy (v ≫ u) (𝟙 _)) := by
  obtain ⟨u, P, D, h, _⟩ := exchange_span O T x y
  obtain ⟨v, P', D', h', _⟩ := exchange_span T O y x
  exact ⟨u, v, P, D, P', D', h, h', h.twice h', h'.twice h⟩

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles
