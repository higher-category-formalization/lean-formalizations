module

public import LeanFormalizations.Quasicategories.SimplicialMappingPathComparison
import all LeanFormalizations.Quasicategories.SimplicialMappingPathComparison
import all LeanFormalizations.Quasicategories.OneSidedFibrationFiberwiseEquivalence
public import LeanFormalizations.Quasicategories.LeftFibrationStrictCap
import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.LeftFibrationCategoricalEquivalence

/-!
# An inverse to the dependent-arrow projection over all boundaries

Lane B. The projection in rzk-shott `08-covariant.rzk.md` (RS17, 8.15)
sends a lift to the path of targets of its contraction. Section 9 uses the
comparison with the base arrow varying. We construct one map of simplicial sets
over the entire boundary object, including both inverse homotopies there.
The input is an arbitrary simplicial left fibration. Interpreting the chosen
synthetic proof terms requires a separate semantics.
-/

@[expose] public section
open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  HomotopicalAlgebra MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.CovariantLiftFamily
open SimplicialMappingPath

noncomputable section
variable {E B : SSet.{u}} (p : E ⟶ B)

/-- Forget the target of the lift, retaining the whole base edge and initial value. -/
def input : paths E ⟶ obj p :=
  pullback.lift ((ihom Δ[1]).map p) (arrowEndpoint E 0) (arrowEndpoint_postcomp 0 p)

@[reassoc (attr := simp)] theorem input_path :
    input p ≫ path p = (ihom Δ[1]).map p := pullback.lift_fst ..
@[reassoc (attr := simp)] theorem input_source :
    input p ≫ source p = arrowEndpoint E 0 := pullback.lift_snd ..
@[reassoc] theorem input_target :
    input p ≫ target p = arrowEndpoint E 1 ≫ p := by
  rw [target, input_path_assoc, arrowEndpoint_postcomp]

/-- A base edge, a point over its source and a point over its target. -/
abbrev Boundary := pullback p (target p)

/-- Retain all three parameters of a lift. -/
def boundary : paths E ⟶ Boundary p :=
  pullback.lift (arrowEndpoint E 1) (input p) (input_target p).symm

@[reassoc (attr := simp)] theorem boundary_end :
    boundary p ≫ pullback.fst p (target p) = arrowEndpoint E 1 := pullback.lift_fst ..
@[reassoc (attr := simp)] theorem boundary_input :
    boundary p ≫ pullback.snd p (target p) = input p := pullback.lift_snd ..

variable {p}

set_option backward.isDefEq.respectTransparency false in
/-- The space of lifts with prescribed input is trivial over the input family. -/
theorem input_rlp (hp : leftFibrations p) : (monomorphisms SSet.{u}).rlp (input p) := by
  intro A D i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  have h := congrArg (· ≫ source p) sq.w
  have k := congrArg (· ≫ path p) sq.w
  simp only [Category.assoc, input_source, input_path] at h k
  let c := b ≫ source p
  let q := b ≫ path p
  have hc : c ≫ p = q ≫ arrowEndpoint B 0 := by
    simp only [c, q, Category.assoc, source, path, pullback.condition]
  have H := rlp_monomorphisms_internalHomComparison_of_leftAnodyne
    leftAnodyneExtensions_initialEndpoint hp
    (Functor.PullbackObjObj.ofHasPullback internalHom initialFace p)
  obtain ⟨m, hm, hb, he⟩ := exists_relativePathLift initialFace i p (H i hi)
    a q (snd Δ[0] D ≫ c) (by rw [initialBoundary, h, whiskerLeft_snd_assoc]) k
    (by rw [Category.assoc, hc, initialBoundary])
  rw [initialBoundary] at he
  have hs := congrArg (lift (stdSimplex.isTerminalObj₀.from D) (𝟙 D) ≫ ·) he
  simp only [lift_snd_assoc, Category.id_comp] at hs
  refine ⟨⟨⟨m, hm, ?_⟩⟩⟩
  apply pullback.hom_ext
  · exact (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (input_path p)).trans hb)
  · exact (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (input_source p)).trans hs)

set_option backward.isDefEq.respectTransparency false in
/-- The projection remembering both ends still lifts all left horns. -/
theorem boundary_left (hp : leftFibrations p) : leftFibrations (boundary p) := by
  intro A D i hi
  refine ⟨fun {a b} sq ↦ ?_⟩
  let z := b ≫ pullback.snd p (target p)
  let v := b ≫ pullback.fst p (target p)
  have hz : a ≫ input p = i ≫ z := by
    simpa only [Category.assoc, boundary_input, z] using
      congrArg (· ≫ pullback.snd p (target p)) sq.w
  have hv : a ≫ arrowEndpoint E 1 = i ≫ v := by
    simpa only [Category.assoc, boundary_end, v] using
      congrArg (· ≫ pullback.fst p (target p)) sq.w
  have h₀ := congrArg (· ≫ source p) hz
  have hk := congrArg (· ≫ path p) hz
  simp only [Category.assoc, input_source, input_path] at h₀ hk
  have H := leftFibrations_internalHomComparison hp
    (Functor.PullbackObjObj.ofHasPullback internalHom endpointInclusion p)
  obtain ⟨m, hm, hb, he⟩ := exists_relativePathLift endpointInclusion i p (H i hi)
    a (z ≫ path p) (endpointFamily (z ≫ source p) v)
    (by rw [bothBoundary, h₀, hv, endpointFamily_pre]) hk (by
      rw [endpointFamily_post, bothBoundary, Category.assoc, Category.assoc]
      simp only [v, z, source, path, target, Category.assoc, pullback.condition])
  rw [bothBoundary] at he
  have h₁ := congrArg (discreteEndpoint true D ≫ ·) he
  have h₂ := congrArg (discreteEndpoint false D ≫ ·) he
  simp only [endpointFamily_true] at h₁
  simp only [endpointFamily_false] at h₂
  refine ⟨⟨⟨m, hm, ?_⟩⟩⟩
  apply pullback.hom_ext
  · rw [Category.assoc, boundary_end, h₁]
  · rw [Category.assoc, boundary_input]
    change m ≫ input p = z
    apply pullback.hom_ext
    · rw [Category.assoc, input_path, hb]
    · rw [Category.assoc, input_source, h₂]

private theorem left_of_trivial {X Y : SSet.{u}} {f : X ⟶ Y}
    (h : (monomorphisms SSet.{u}).rlp f) : leftFibrations f := by
  rintro _ _ _ ⟨i, _⟩
  exact h _ (show Mono _ by infer_instance)

private theorem cylinder {A X Y : SSet.{u}} {q : X ⟶ Y} {f g : A ⟶ X}
    (hq : (monomorphisms SSet.{u}).rlp q) (h : f ≫ q = g ≫ q) :
    ∃ H : A ⊗ Δ[1] ⟶ X, ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧ H ≫ q = fst A Δ[1] ≫ g ≫ q := by
  obtain ⟨K, h₀, h₁, hk⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hq h rfl
  let e : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} := yonedaEquiv.symm coherentIso.hom.edge
  refine ⟨A ◁ e ≫ K, ?_, ?_, ?_⟩
  · rw [← h₀, ← Category.assoc]
    congr 1
  · rw [← h₁, ← Category.assoc]
    congr 1
  · rw [Category.assoc, hk, whiskerLeft_fst_assoc]

/-- Each homotopy is a homotopy in the slice, with the entire boundary fixed. -/
def InverseOver {X Y T : SSet.{u}} (l : X ⟶ T) (r : Y ⟶ T) (j : X ⟶ Y) : Prop :=
  ∃ g : Y ⟶ X, g ≫ l = r ∧
    (∃ H : X ⊗ Δ[1] ⟶ X, ι₀ ≫ H = 𝟙 X ∧ ι₁ ≫ H = j ≫ g ∧ H ≫ l = fst X Δ[1] ≫ l) ∧
    (∃ K : Y ⊗ Δ[1] ⟶ Y, ι₀ ≫ K = 𝟙 Y ∧ ι₁ ≫ K = g ≫ j ∧ K ≫ r = fst Y Δ[1] ≫ r)

private theorem inverse_of_factorization {X Y M T : SSet.{u}} {l : X ⟶ T} {r : Y ⟶ T}
    (hl : leftFibrations l) (hr : leftFibrations r) {j : X ⟶ Y} (w : j ≫ r = l)
    {a : X ⟶ M} {b : M ⟶ Y} (ha : leftAnodyneExtensions a)
    (hb : (monomorphisms SSet.{u}).rlp b) (hab : a ≫ b = j) : InverseOver l r j := by
  have hw : a ≫ b ≫ r = l := by rw [← Category.assoc, hab, w]
  obtain ⟨d, H, had, hd, h₀, h₁, _, hH⟩ :=
    exists_relativeDeformationRetraction_of_leftAnodyne ha hl
      (leftFibrations.comp_mem _ _ (left_of_trivial hb) hr) hw
  obtain ⟨s, _, hs, _⟩ := exists_coherentSection_of_rlp_monomorphisms hb
  have hjs : a ≫ b = (j ≫ s) ≫ b := by rw [hab, Category.assoc, hs, Category.comp_id]
  obtain ⟨K, k₀, k₁, hk⟩ := cylinder hb hjs
  refine ⟨s ≫ d, by rw [Category.assoc, hd, ← Category.assoc, hs, Category.id_comp],
    ⟨K ≫ d, ?_, ?_, ?_⟩, ⟨s ▷ Δ[1] ≫ H ≫ b, ?_, ?_, ?_⟩⟩
  · rw [← Category.assoc, k₀, had]
  · rw [← Category.assoc, k₁, Category.assoc]
  · rw [Category.assoc, hd, ← Category.assoc K, hk, Category.assoc,
      Category.assoc, ← Category.assoc _ b, ← hjs, hab, w]
  · rw [ι₀_comp_assoc, reassoc_of% h₀, hs]
  · rw [ι₁_comp_assoc, reassoc_of% h₁, Category.assoc, hab]
  · rw [Category.assoc, Category.assoc, hH, whiskerRight_fst_assoc, ← Category.assoc s,
      hs, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
-- Factor over S, but take the deformation over T. In general T is not Kan.
private theorem cancel_parameters {X Y T S : SSet.{u}} {l : X ⟶ T} {r : Y ⟶ T}
    (q : T ⟶ S) (hl : leftFibrations l) (hr : leftFibrations r)
    (hx : (monomorphisms SSet.{u}).rlp (l ≫ q)) (hy : (monomorphisms SSet.{u}).rlp (r ≫ q))
    {j : X ⟶ Y} (w : j ≫ r = l) : InverseOver l r j := by
  let i : Over.mk (l ≫ q) ⟶ Over.mk (r ≫ q) := Over.homMk j (by change j ≫ r ≫ q = l ≫ q; rw [← Category.assoc, w])
  have he (v : Δ[0] ⟶ S) :
      IsIso (toKanHomotopyCategory.map ((Over.pullback v).map i).left) := by
    have aux {Z : Over S} (hz : (monomorphisms SSet.{u}).rlp Z.hom) :
        IsIso (toKanHomotopyCategory.map ((Over.pullback v).obj Z).hom) := by
      let t : Z ⟶ Over.mk (𝟙 S) := Over.homMk Z.hom (Category.comp_id _)
      have := kanIso_pullback_of_rlp_monomorphisms t hz v
      have h : IsIso ((Over.pullback v).obj (Over.mk (𝟙 S))).hom := by
        change IsIso (pullback.snd (𝟙 S) v)
        infer_instance
      rw [← Over.w ((Over.pullback v).map t), Functor.map_comp]
      infer_instance
    have := aux (Z := Over.mk (l ≫ q)) hx
    have := aux (Z := Over.mk (r ≫ q)) hy
    have : IsIso (toKanHomotopyCategory.map ((Over.pullback v).map i).left ≫
        toKanHomotopyCategory.map ((Over.pullback v).obj (Over.mk (r ≫ q))).hom) := by
      rw [← Functor.map_comp, Over.w]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map
      ((Over.pullback v).obj (Over.mk (r ≫ q))).hom)
  obtain ⟨M, a, b, fac, _, ha, hb⟩ :=
    factors_leftFibration_comparison i (left_of_trivial hx) (left_of_trivial hy) he
  exact inverse_of_factorization hl hr w ha hb (congrArg Over.Hom.left fac)

variable (p)

/-- A choice made once over every base arrow and every initial point. -/
structure Contraction where
  center : obj p ⟶ paths E
  section_eq : center ≫ input p = 𝟙 (obj p)
  hom : paths E ⊗ Δ[1] ⟶ paths E
  start : ι₀ ≫ hom = input p ≫ center
  finish : ι₁ ≫ hom = 𝟙 (paths E)
  over_input : hom ≫ input p = fst (paths E) Δ[1] ≫ input p

theorem exists_contraction (hp : leftFibrations p) : Nonempty (Contraction p) := by
  have h := input_rlp hp
  obtain ⟨s, _, hs, _⟩ := exists_coherentSection_of_rlp_monomorphisms h
  obtain ⟨H, h₀, h₁, hH⟩ := cylinder h
    (show (input p ≫ s) ≫ input p = 𝟙 _ ≫ input p by
      rw [Category.assoc, hs, Category.comp_id, Category.id_comp])
  exact ⟨⟨s, hs, H, h₀, h₁, by rw [hH, Category.id_comp]⟩⟩

variable {p} (c : Contraction p)

/-- Prescribed constant base path and transported source for the vertical path. -/
def verticalInput : obj p ⟶ obj p :=
  pullback.lift (target p ≫ constantPath B) (c.center ≫ arrowEndpoint E 1) (by
    rw [Category.assoc, constantPath_endpoint, Category.comp_id, Category.assoc,
      ← input_target, ← Category.assoc, c.section_eq, Category.id_comp])

abbrev Vertical := pullback (input p) (verticalInput c)
abbrev forgetEnd : Vertical c ⟶ obj p := pullback.snd (input p) (verticalInput c)
abbrev verticalPath : Vertical c ⟶ paths E := pullback.fst (input p) (verticalInput c)

@[reassoc] theorem vertical_base :
    verticalPath c ≫ (ihom Δ[1]).map p = forgetEnd c ≫ target p ≫ constantPath B := by
  rw [← input_path, ← Category.assoc, verticalPath, pullback.condition, Category.assoc]
  simp only [verticalInput, path, pullback.lift_fst, forgetEnd]

/-- The output value, together with the original input. -/
def verticalBoundary : Vertical c ⟶ Boundary p :=
  pullback.lift (verticalPath c ≫ arrowEndpoint E 1) (forgetEnd c) (by
    rw [Category.assoc, ← arrowEndpoint_postcomp, ← Category.assoc, vertical_base,
      Category.assoc, Category.assoc, constantPath_endpoint, Category.comp_id])

private def changeInput : Boundary p ⟶ Boundary p :=
  pullback.lift (pullback.fst p (target p)) (pullback.snd p (target p) ≫ verticalInput c)
    (by
      rw [Category.assoc, show verticalInput c ≫ target p = target p by
        rw [target, ← Category.assoc]
        simp [verticalInput, path, target]]
      exact pullback.condition)

private theorem vertical_left (hp : leftFibrations p) : leftFibrations (verticalBoundary c) := by
  apply leftFibrations.of_isPullback (f := changeInput c) (f' := verticalPath c) _ (boundary_left hp)
  have w : verticalPath c ≫ boundary p = verticalBoundary c ≫ changeInput c := by
    apply pullback.hom_ext
    · simp [verticalBoundary, changeInput]
    · simp [changeInput, verticalBoundary, verticalPath, forgetEnd, pullback.condition]
  refine IsPullback.mk' w ?_ ?_
  · intro T a b h k
    apply pullback.hom_ext
    · exact h
    · simpa only [Category.assoc, verticalBoundary, pullback.lift_snd] using
        congrArg (· ≫ pullback.snd p (target p)) k
  · intro T a b h
    have h₀ := congrArg (· ≫ pullback.snd p (target p)) h
    have h₁ := congrArg (· ≫ pullback.fst p (target p)) h
    simp only [Category.assoc, boundary_input, boundary_end, changeInput,
      pullback.lift_snd, pullback.lift_fst] at h₀ h₁
    refine ⟨pullback.lift a (b ≫ pullback.snd p (target p)) (by rw [Category.assoc, h₀]),
      pullback.lift_fst .., ?_⟩
    apply pullback.hom_ext <;>
      simp only [verticalBoundary, verticalPath, forgetEnd, Category.assoc, pullback.lift_fst,
        pullback.lift_snd, pullback.lift_fst_assoc, h₁]

/-- Evaluate the actual contraction on the target, with time as the path coordinate. -/
def projected : paths E ⟶ paths E :=
  MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u}) (paths E)).hom ≫ c.hom ≫ arrowEndpoint E 1)

theorem projected_start :
    projected c ≫ arrowEndpoint E 0 = input p ≫ c.center ≫ arrowEndpoint E 1 := by
  rw [projected, curry_arrowEndpoint, ← ι₀_braiding_eq_leftCylinderEndpoint, Category.assoc,
    SymmetricCategory.symmetry_assoc, reassoc_of% c.start]

theorem projected_finish : projected c ≫ arrowEndpoint E 1 = arrowEndpoint E 1 := by
  rw [projected, curry_arrowEndpoint, ← ι₁_braiding_eq_leftCylinderEndpoint, Category.assoc,
    SymmetricCategory.symmetry_assoc, reassoc_of% c.finish]

theorem projected_base :
    projected c ≫ (ihom Δ[1]).map p = input p ≫ target p ≫ constantPath B := by
  rw [projected, ← curry_natural_right, constantPath, ← curry_natural_left, ← curry_natural_left]
  congr 1
  rw [Category.assoc, Category.assoc, ← input_target, ← Category.assoc c.hom, c.over_input,
    Category.assoc, braiding_hom_fst_assoc, whiskerLeft_snd, whiskerLeft_snd_assoc]

/-- The map from the dependent arrow to its prescribed endpoint path. -/
def comparison : paths E ⟶ Vertical c :=
  pullback.lift (projected c) (input p) (by
    apply pullback.hom_ext
    · rw [Category.assoc, input_path, projected_base]
      simp only [verticalInput, pullback.lift_fst, Category.assoc]
    · rw [Category.assoc, input_source, projected_start]
      simp only [verticalInput, pullback.lift_snd, Category.assoc])

@[reassoc (attr := simp)] theorem comparison_path :
    comparison c ≫ verticalPath c = projected c := pullback.lift_fst ..

@[reassoc (attr := simp)] theorem comparison_boundary :
    comparison c ≫ verticalBoundary c = boundary p := by
  apply pullback.hom_ext
  · simp only [Category.assoc, verticalBoundary, pullback.lift_fst, comparison_path_assoc,
      projected_finish, boundary_end]
  · simp only [Category.assoc, verticalBoundary, forgetEnd, pullback.lift_snd, boundary_input,
      comparison]

/-- RS17 8.15, varying all three inputs. A single inverse and both homotopies
live over the prescribed boundary, even for a non-Kan base. -/
theorem comparison_inverse (hp : leftFibrations p) :
    InverseOver (boundary p) (verticalBoundary c) (comparison c) := by
  have hx : (monomorphisms SSet.{u}).rlp
      (boundary p ≫ pullback.snd p (target p)) := by
    rw [boundary_input]
    exact input_rlp hp
  have hy : (monomorphisms SSet.{u}).rlp
      (verticalBoundary c ≫ pullback.snd p (target p)) := by
    rw [verticalBoundary, pullback.lift_snd]
    exact (monomorphisms _).rlp.of_isPullback (IsPullback.of_hasPullback _ _) (input_rlp hp)
  exact cancel_parameters _ (boundary_left hp) (vertical_left c hp) hx hy (comparison_boundary c)

end

end LeanFormalizations.Quasicategories.CovariantLiftFamily
