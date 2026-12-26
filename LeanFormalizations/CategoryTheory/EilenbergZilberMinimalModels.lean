module

public import LeanFormalizations.CategoryTheory.EilenbergZilberThinSubpresheaves
public import LeanFormalizations.CategoryTheory.PresheafCylinderMovingBoundary
import LeanFormalizations.CategoryTheory.EilenbergZilberCellularAttachments
import Mathlib.CategoryTheory.Category.Preorder

/-!
# Minimal models of Eilenberg–Zilber presheaves

Cisinski, *Higher Categories and Homotopical Algebra*, Theorem 5.1.7.
The maximal thin subpresheaf supplied by the first Zorn argument is a
minimal model. The second Zorn argument builds its actual retraction and
homotopy relative to the subpresheaf.
-/

open CategoryTheory CategoryTheory.Limits Opposite HomotopicalAlgebra
open LeanFormalizations.PresheafCylinder
open LeanFormalizations.PresheafCylinder.RelativeCylinderData

universe u v w i

namespace LeanFormalizations.EilenbergZilber

namespace CellAttachment

variable {A : Type u} [Category.{v} A] (E : EilenbergZilber A)
  {F : Aᵒᵖ ⥤ Type (max w v)} {a : A}
  (S : Subfunctor F) (x : F.obj (op a))

abbrev characteristic : uliftYoneda.{w}.obj a ⟶ F := uliftYonedaEquiv.symm x

def enlarged : Subfunctor F := S ⊔ Subfunctor.range (characteristic x)

def inclusion : S.toFunctor ⟶ (enlarged S x).toFunctor :=
  Subfunctor.homOfLe le_sup_left

def attached : uliftYoneda.{w}.obj a ⟶ (enlarged S x).toFunctor :=
  Subfunctor.lift (characteristic x) le_sup_right

variable (q : (E.boundary a).uliftFunctor.{w} ⟶ S.toFunctor)
  (hq : q ≫ S.ι = (E.boundary a).uliftFunctorInclusion ≫ characteristic x)

include hq in
private theorem boundary_val {b : A} (g : (E.boundary a).uliftFunctor.{w}.obj (op b)) :
    (q.app (op b) g).1 = restrict F g.down.1 x := by
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hq (op b)) g

include hq in
private theorem mem_iff_boundary (hout : x ∉ S.obj (op a)) {b : A} (f : b ⟶ a) :
    restrict F f x ∈ S.obj (op b) ↔ E.boundary a f := by
  classical
  constructor
  · intro hf
    apply (E.mem_boundary_iff_not_splitEpi f).2
    intro hepi
    let : IsSplitEpi f := hepi
    have h := S.map (section_ f).op hf
    change restrict F (section_ f) (restrict F f x) ∈ S.obj (op a) at h
    rw [← restrict_comp, IsSplitEpi.id, restrict_id] at h
    exact hout h
  · intro hf
    let g : (E.boundary a).uliftFunctor.{w}.obj (op b) := ULift.up ⟨f, hf⟩
    exact (boundary_val E S x q hq g) ▸ (q.app (op b) g).2

include hq in
theorem isPullback (hout : x ∉ S.obj (op a)) :
    IsPullback q (E.boundary a).uliftFunctorInclusion (inclusion S x) (attached S x) := by
  apply IsPullback.of_forall_isPullback_app
  intro b
  obtain ⟨b⟩ := b
  apply (Types.isPullback_iff _ _ _ _).2
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro g
    exact Subtype.ext (boundary_val E S x q hq g)
  · intro f g heq
    exact congrArg ULift.up (Subtype.ext (congrArg ULift.down heq.2))
  · intro y f e
    have hval : y.1 = restrict F f.down x := congrArg Subtype.val e
    have hf : E.boundary a f.down := (mem_iff_boundary E S x q hq hout f.down).1 (hval ▸ y.2)
    let g : (E.boundary a).uliftFunctor.{w}.obj (op b) := ULift.up ⟨f.down, hf⟩
    exact ⟨g, Subtype.ext ((boundary_val E S x q hq g).trans hval.symm), rfl⟩

private theorem negative_of_outside {b : A} (f : (uliftYoneda.{w}.obj a).obj (op b))
    (hf : f ∉ Set.range ((E.boundary a).uliftFunctorInclusion.{w}.app (op b))) :
    E.negative f.down := by
  apply E.negative_of_splitEpi
  by_contra h
  exact hf ⟨ULift.up ⟨f.down, (E.mem_boundary_iff_not_splitEpi f.down).2 h⟩, rfl⟩

include hq in
theorem isPushout (hn : E.Nondegenerate F x) (hout : x ∉ S.obj (op a)) :
    IsPushout q (E.boundary a).uliftFunctorInclusion (inclusion S x) (attached S x) := by
  classical
  apply IsPushout.of_forall_isPushout_app
  intro b
  obtain ⟨b⟩ := b
  let : Mono ((inclusion S x).app (op b)) :=
    (mono_iff_injective _).2 fun y z he => by
      apply Subtype.ext
      exact congrArg (fun t : (enlarged S x).toFunctor.obj (op b) => t.1) he
  apply Types.isPushout_of_isPullback_of_mono' ((isPullback E S x q hq hout).app (op b))
  · apply Set.eq_univ_of_forall
    intro y
    rcases y.2 with hS | ⟨f, hf⟩
    · exact Or.inl ⟨⟨y.1, hS⟩, Subtype.ext rfl⟩
    · exact Or.inr ⟨f, Subtype.ext hf⟩
  · intro f g hf hg e
    have he : restrict F f.down x = restrict F g.down x := congrArg Subtype.val e
    let P : E.Decomposition F (restrict F f.down x) :=
      ⟨a, f.down, x, negative_of_outside E f hf, hn, rfl⟩
    let Q : E.Decomposition F (restrict F f.down x) :=
      ⟨a, g.down, x, negative_of_outside E g hg, hn, he.symm⟩
    obtain ⟨_, _, unique⟩ := E.existsUnique_decomposition F (restrict F f.down x)
    have ePQ : P = Q := (unique P trivial).trans (unique Q trivial).symm
    have h := congrArg (fun R : E.Decomposition F (restrict F f.down x) =>
      (⟨R.shape, R.degeneracy⟩ : Σ c : A, b ⟶ c)) ePQ
    change (⟨a, f.down⟩ : Σ c : A, b ⟶ c) = ⟨a, g.down⟩ at h
    exact congrArg ULift.up (eq_of_heq (Sigma.mk.inj h).2)


theorem boundaryFactors_of_minimal_missing_degree
    (hbelow : ∀ {b : A} (y : F.obj (op b)), E.degree b < E.degree a →
      E.Nondegenerate F y → y ∈ S.obj (op b)) :
    ∃ q : (E.boundary a).uliftFunctor.{w} ⟶ S.toFunctor,
      q ≫ S.ι = (E.boundary a).uliftFunctorInclusion ≫ characteristic x := by
  let boundaryMap := (E.boundary a).uliftFunctorInclusion ≫ characteristic x
  have hr : Subfunctor.range boundaryMap ≤ S := by
    intro b y hy
    obtain ⟨⟨⟨f, c, hc, g, k, rfl⟩⟩, rfl⟩ := hy
    change restrict F (g ≫ k) x ∈ S.obj b
    obtain ⟨P, _, _⟩ := E.existsUnique_decomposition F (restrict F (g ≫ k) x)
    have hy : restrict F (g ≫ k) x ∈ (E.skeletonLT F (E.degree a)).obj b :=
      ⟨c, g, restrict F k x, hc, (restrict_comp F g k x).symm⟩
    have hdeg := (E.mem_skeletonLT_iff_degree_generator F (E.degree a) P).1 hy
    have hm := S.map P.degeneracy.op (hbelow P.generator hdeg P.nondegenerate)
    change restrict F P.degeneracy P.generator ∈ S.obj b at hm
    rw [P.restrict_eq] at hm
    exact hm
  exact ⟨Subfunctor.lift boundaryMap hr, Subfunctor.lift_ι boundaryMap hr⟩

theorem lt_enlarged (hout : x ∉ S.obj (op a)) : S < enlarged S x := by
  refine lt_of_le_not_ge le_sup_left (fun h => hout (h (op a) ?_))
  exact Or.inr ⟨ULift.up (𝟙 a), restrict_id F x⟩


theorem exists_least_missing_nondegenerate (hS : S ≠ ⊤) :
    ∃ (a : A) (x : F.obj (op a)), E.Nondegenerate F x ∧ x ∉ S.obj (op a) ∧
      ∀ {b : A} (z : F.obj (op b)), E.degree b < E.degree a →
        E.Nondegenerate F z → z ∈ S.obj (op b) := by
  classical
  have hmissing : ∃ z : Σ a : A, F.obj (op a), z.2 ∉ S.obj (op z.1) := by
    by_contra! hall
    apply hS
    ext a x
    exact ⟨fun _ => trivial, fun _ => hall ⟨a.unop, x⟩⟩
  obtain ⟨⟨a, y⟩, hy⟩ := hmissing
  obtain ⟨P, _, _⟩ := E.existsUnique_decomposition F y
  have hexists : ∃ n : ℕ, ∃ z : Σ a : A, F.obj (op a),
      E.degree z.1 = n ∧ E.Nondegenerate F z.2 ∧ z.2 ∉ S.obj (op z.1) := by
    refine ⟨E.degree P.shape, ⟨P.shape, P.generator⟩, rfl, P.nondegenerate, ?_⟩
    intro h
    exact hy (P.restrict_eq ▸ S.map P.degeneracy.op h)
  obtain ⟨⟨a, x⟩, hd, hn, hx⟩ := Nat.find_spec hexists
  have hbelow {b : A} (z : F.obj (op b)) (hdeg : E.degree b < E.degree a)
      (hnz : E.Nondegenerate F z) : z ∈ S.obj (op b) := by
    by_contra h
    exact Nat.not_lt_of_ge (Nat.find_min' hexists ⟨⟨b, z⟩, rfl, hnz, h⟩) (hd ▸ hdeg)
  exact ⟨a, x, hn, hx, hbelow⟩

/-- A proper subpresheaf admits a strict one-cell enlargement using the actual
boundary of a least-degree missing nondegenerate section. -/
public theorem exists_cellExtension (hS : S ≠ ⊤) :
    ∃ (T : Subfunctor F) (hST : S < T) (a : A) (x : F.obj (op a))
      (q : (E.boundary a).uliftFunctor.{w} ⟶ S.toFunctor)
      (b : uliftYoneda.{w}.obj a ⟶ T.toFunctor),
      b ≫ T.ι = uliftYonedaEquiv.symm x ∧
      IsPushout q (E.boundary a).uliftFunctorInclusion (Subfunctor.homOfLe hST.le) b := by
  obtain ⟨a, x, hn, hx, hbelow⟩ := exists_least_missing_nondegenerate E S hS
  obtain ⟨q, hq⟩ := boundaryFactors_of_minimal_missing_degree E S x hbelow
  exact ⟨enlarged S x, lt_enlarged S x hx, a, x, q, attached S x,
    Subfunctor.lift_ι _ _, isPushout E S x q hq hn hx⟩

end CellAttachment

namespace DirectedUnion

variable {C : Type u} [Category.{v} C] {J : Type i} [Preorder J]
  {F : C ⥤ Type w} (T : J → Subfunctor F) (hT : Monotone T)

def diagram : J ⥤ C ⥤ Type w where
  obj j := (T j).toFunctor
  map f := Subfunctor.homOfLe (hT (leOfHom f))
  map_id j := by
    apply (cancel_mono (T j).ι).mp
    simp only [Subfunctor.homOfLe_ι, Category.id_comp]
  map_comp f g := by
    apply (cancel_mono (T _).ι).mp
    simp only [Category.assoc, Subfunctor.homOfLe_ι]

def unionInclusion (j : J) : (T j).toFunctor ⟶ (⨆ k, T k).toFunctor :=
  Subfunctor.homOfLe (le_iSup T j)

def unionCocone : Cocone (diagram T hT) where
  pt := (⨆ k, T k).toFunctor
  ι.app j := unionInclusion T j
  ι.naturality j k f := by
    apply (cancel_mono (⨆ k, T k).ι).mp
    simp only [Functor.const_obj_obj, Functor.const_obj_map, Category.id_comp, Category.assoc,
      diagram, unionInclusion, Subfunctor.homOfLe_ι]

omit [Preorder J] in
private theorem exists_stage {U : C} (x : (⨆ k, T k).toFunctor.obj U) :
    ∃ j : J, x.1 ∈ (T j).obj U := by
  simpa only [Subfunctor.iSup_obj, Set.mem_iUnion] using x.2

variable [IsDirectedOrder J]

private theorem compatible_at_stages (s : Cocone (diagram T hT)) {U : C}
    (j k : J) (x : F.obj U) (hj : x ∈ (T j).obj U) (hk : x ∈ (T k).obj U) :
    (s.ι.app j).app U ⟨x, hj⟩ = (s.ι.app k).app U ⟨x, hk⟩ := by
  obtain ⟨l, hjl, hkl⟩ := exists_ge_ge j k
  have fac (m : J) (hml : m ≤ l) (hm : x ∈ (T m).obj U) :
      (s.ι.app m).app U ⟨x, hm⟩ = (s.ι.app l).app U ⟨x, hT hml U hm⟩ := by
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (s.w (homOfLE hml)).symm U) ⟨x, hm⟩
  exact (fac j hjl hj).trans (fac k hkl hk).symm

noncomputable def desc (s : Cocone (diagram T hT)) :
    (⨆ k, T k).toFunctor ⟶ s.pt where
  app U := ↾fun x => (s.ι.app (exists_stage T x).choose).app U ⟨x.1, (exists_stage T x).choose_spec⟩
  naturality U V f := by
    apply ConcreteCategory.hom_ext
    intro x
    let j := (exists_stage T x).choose
    let y := (⨆ k, T k).toFunctor.map f x
    let k := (exists_stage T y).choose
    have hj := (exists_stage T x).choose_spec
    have hk := (exists_stage T y).choose_spec
    change (s.ι.app k).app V ⟨y.1, hk⟩ = s.pt.map f ((s.ι.app j).app U ⟨x.1, hj⟩)
    exact (compatible_at_stages T hT s k j y.1 hk ((T j).map f hj)).trans
      (ConcreteCategory.congr_hom ((s.ι.app j).naturality f) ⟨x.1, hj⟩)

theorem desc_fac (s : Cocone (diagram T hT)) (j : J) :
    unionInclusion T j ≫ desc T hT s = s.ι.app j := by
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro x
  let y := (unionInclusion T j).app U x
  exact compatible_at_stages T hT s (exists_stage T y).choose j x.1
    (exists_stage T y).choose_spec x.2

noncomputable def unionCocone_isColimit : IsColimit (unionCocone T hT) where
  desc := desc T hT
  fac := desc_fac T hT
  uniq s n hn := by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro x
    obtain ⟨j, hj⟩ := exists_stage T x
    let y : (T j).toFunctor.obj U := ⟨x.1, hj⟩
    have h := (hn j).trans (desc_fac T hT s j).symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h U) y



/-- A compatible family of maps out of the members of a directed family of
subfunctors extends uniquely along the actual inclusions into their union. -/
public theorem existsUnique_hom_from_iSup {Y : C ⥤ Type w}
    (g : ∀ j, (T j).toFunctor ⟶ Y)
    (hcompat : ∀ j k (h : j ≤ k), Subfunctor.homOfLe (hT h) ≫ g k = g j) :
    ∃! m : (⨆ j, T j).toFunctor ⟶ Y,
      ∀ j, Subfunctor.homOfLe (le_iSup T j) ≫ m = g j := by
  let s : Cocone (diagram T hT) := ⟨Y, {
    app := g
    naturality j k f := (hcompat j k (leOfHom f)).trans (Category.comp_id _).symm }⟩
  let hs := unionCocone_isColimit T hT
  exact ⟨hs.desc s, hs.fac s, fun _ hm => hs.uniq s _ hm⟩

include hT in
/-- Maps out of a directed union are determined by their restrictions to each stage. -/
public theorem hom_iSup_ext {Y : C ⥤ Type w} {f g : (⨆ j, T j).toFunctor ⟶ Y}
    (h : ∀ j, Subfunctor.homOfLe (le_iSup T j) ≫ f = Subfunctor.homOfLe (le_iSup T j) ≫ g) :
    f = g :=
  (unionCocone_isColimit T hT).hom_ext h

open LeanFormalizations.PresheafCylinder HomotopicalAlgebra in
theorem glueRelativeRetractions [Nonempty J] [ModelCategory (C ⥤ Type w)]
    (I : RelativeCylinderData (C ⥤ Type w)) [PreservesColimitsOfShape J I.cylinder]
    (S : Subfunctor F) (hS : ∀ j, S ≤ T j)
    (r : ∀ j, (T j).toFunctor ⟶ S.toFunctor)
    (H : ∀ j, I.cylinder.obj (T j).toFunctor ⟶ F)
    (hr : ∀ j, Subfunctor.homOfLe (hS j) ≫ r j = 𝟙 S.toFunctor)
    (h₀ : ∀ j, I.endpoint₀.app (T j).toFunctor ≫ H j = (T j).ι)
    (h₁ : ∀ j, I.endpoint₁.app (T j).toFunctor ≫ H j = r j ≫ S.ι)
    (hfix : ∀ j, I.cylinder.map (Subfunctor.homOfLe (hS j)) ≫ H j =
      I.projection.app S.toFunctor ≫ S.ι)
    (rcomp : ∀ j k (f : j ⟶ k), (diagram T hT).map f ≫ r k = r j)
    (hcomp : ∀ j k (f : j ⟶ k), I.cylinder.map ((diagram T hT).map f) ≫ H k = H j) :
    let U := ⨆ j, T j
    let s : S.toFunctor ⟶ U.toFunctor :=
      Subfunctor.homOfLe ((hS (Classical.arbitrary J)).trans (le_iSup T (Classical.arbitrary J)))
    ∃ (R : U.toFunctor ⟶ S.toFunctor) (G : I.cylinder.obj U.toFunctor ⟶ F),
      s ≫ R = 𝟙 S.toFunctor ∧ I.endpoint₀.app U.toFunctor ≫ G = U.ι ∧
      I.endpoint₁.app U.toFunctor ≫ G = R ≫ S.ι ∧
      I.cylinder.map s ≫ G = I.projection.app S.toFunctor ≫ S.ι ∧
      ∀ j, unionInclusion T j ≫ R = r j ∧ I.cylinder.map (unionInclusion T j) ≫ G = H j := by
  classical
  dsimp only
  let U := ⨆ j, T j
  let ur := unionCocone_isColimit T hT
  let uh := isColimitOfPreserves I.cylinder ur
  let cr : Cocone (diagram T hT) := ⟨S.toFunctor, {
    app := r
    naturality j k f := by
      exact (rcomp j k f).trans (Category.comp_id _).symm }⟩
  let ch : Cocone (diagram T hT ⋙ I.cylinder) := ⟨F, {
    app := H
    naturality j k f := by
      exact (hcomp j k f).trans (Category.comp_id _).symm }⟩
  let R : U.toFunctor ⟶ S.toFunctor := ur.desc cr
  let G : I.cylinder.obj U.toFunctor ⟶ F := uh.desc ch
  have rf (j : J) : unionInclusion T j ≫ R = r j := ur.fac cr j
  have gf (j : J) : I.cylinder.map (unionInclusion T j) ≫ G = H j := uh.fac ch j
  have base (j : J) :
      Subfunctor.homOfLe (hS j) ≫ unionInclusion T j =
        Subfunctor.homOfLe ((hS (Classical.arbitrary J)).trans (le_iSup T (Classical.arbitrary J))) := by
    apply NatTrans.ext
    funext W
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  refine ⟨R, G, ?_, ?_, ?_, ?_, fun j => ⟨rf j, gf j⟩⟩
  · rw [← base (Classical.arbitrary J), Category.assoc, rf, hr]
  · apply ur.hom_ext
    intro j
    change unionInclusion T j ≫ I.endpoint₀.app U.toFunctor ≫ G = unionInclusion T j ≫ U.ι
    have hn : unionInclusion T j ≫ I.endpoint₀.app U.toFunctor =
        I.endpoint₀.app (T j).toFunctor ≫ I.cylinder.map (unionInclusion T j) :=
      I.endpoint₀.naturality (unionInclusion T j)
    rw [← Category.assoc, hn, Category.assoc, gf, h₀]
    exact (Subfunctor.homOfLe_ι _).symm
  · apply ur.hom_ext
    intro j
    change unionInclusion T j ≫ I.endpoint₁.app U.toFunctor ≫ G =
      unionInclusion T j ≫ R ≫ S.ι
    have hn : unionInclusion T j ≫ I.endpoint₁.app U.toFunctor =
        I.endpoint₁.app (T j).toFunctor ≫ I.cylinder.map (unionInclusion T j) :=
      I.endpoint₁.naturality (unionInclusion T j)
    calc
      _ = (unionInclusion T j ≫ I.endpoint₁.app U.toFunctor) ≫ G :=
        (Category.assoc _ _ _).symm
      _ = (I.endpoint₁.app (T j).toFunctor ≫ I.cylinder.map (unionInclusion T j)) ≫ G :=
        hn =≫ G
      _ = I.endpoint₁.app (T j).toFunctor ≫ H j := (Category.assoc _ _ _).trans
        (I.endpoint₁.app _ ≫= gf j)
      _ = r j ≫ S.ι := h₁ j
      _ = (unionInclusion T j ≫ R) ≫ S.ι := (rf j).symm =≫ S.ι
      _ = _ := Category.assoc _ _ _
  · rw [← base (Classical.arbitrary J), I.cylinder.map_comp, Category.assoc, gf, hfix]

end DirectedUnion

namespace MinimalModelClosure

variable {A : Type u} [Category.{v} A] [ModelCategory (Aᵒᵖ ⥤ Type (max w v))]
  (E : EilenbergZilber A) (I : RelativeCylinderData (Aᵒᵖ ⥤ Type (max w v)))
  {F : Aᵒᵖ ⥤ Type (max w v)} (S : Subfunctor F)

theorem eq_of_internal_boundaryHomotopy (hS : E.IsThin I S) {a : A}
    (x y : S.toFunctor.obj (op a)) (hxy : E.SectionBoundaryHomotopic I x y) : x = y := by
  apply hS.eq_of_boundaryHomotopic
  obtain ⟨hb, H, h₀, h₁, hj⟩ := hxy
  have hx : uliftYonedaEquiv.symm x ≫ S.ι = uliftYonedaEquiv.symm x.1 :=
    uliftYonedaEquiv_symm_comp x S.ι
  have hy : uliftYonedaEquiv.symm y ≫ S.ι = uliftYonedaEquiv.symm y.1 :=
    uliftYonedaEquiv_symm_comp y S.ι
  refine ⟨?_, H ≫ S.ι, ?_, ?_, ?_⟩
  · rw [← hx, ← hy, ← Category.assoc, ← Category.assoc, hb]
  · rw [← Category.assoc, h₀, hx]
  · rw [← Category.assoc, h₁, hy]
  · rw [← Category.assoc, hj, Category.assoc, Category.assoc, hx]

theorem inclusion_is_trivialCofibration_of_deformationRetract
    (mono_cof : ∀ {U V : Aᵒᵖ ⥤ Type (max w v)} {f : U ⟶ V}, Mono f → Cofibration f)
    [IsFibrant F] (r : F ⟶ S.toFunctor) (H : I.cylinder.obj F ⟶ F)
    (hr : S.ι ≫ r = 𝟙 S.toFunctor)
    (h₀ : I.endpoint₀.app F ≫ H = 𝟙 F)
    (h₁ : I.endpoint₁.app F ≫ H = r ≫ S.ι) :
    IsFibrant S.toFunctor ∧ trivialCofibrations _ S.ι := by
  have hz : Fibration (terminal.from F) := inferInstance
  have fr : RetractArrow (terminal.from S.toFunctor) (terminal.from F) := by
    refine ⟨Arrow.homMk S.ι (𝟙 _) (terminalIsTerminal.hom_ext _ _),
      Arrow.homMk r (𝟙 _) (terminalIsTerminal.hom_ext _ _), ?_⟩
    apply Arrow.hom_ext
    · exact hr
    · exact Category.comp_id _
  have wf : RetractArrow S.ι (r ≫ S.ι) := by
    refine ⟨Arrow.homMk S.ι (𝟙 _) ?_, Arrow.homMk r (𝟙 _) (Category.comp_id _).symm, ?_⟩
    · change S.ι ≫ (r ≫ S.ι) = S.ι ≫ 𝟙 F
      rw [Category.comp_id, ← Category.assoc, hr, Category.id_comp]
    · apply Arrow.hom_ext
      · exact hr
      · exact Category.comp_id _
  let : WeakEquivalence (I.projection.app F) := I.weakEquivalence_projection F
  let : WeakEquivalence (𝟙 F) := (weakEquivalence_iff _).2 ((weakEquivalences _).id_mem F)
  let : WeakEquivalence (I.endpoint₀.app F) :=
    weakEquivalence_of_postcomp_of_fac (I.endpoint₀_projection F)
  let : WeakEquivalence (I.endpoint₁.app F) :=
    weakEquivalence_of_postcomp_of_fac (I.endpoint₁_projection F)
  let : WeakEquivalence H := weakEquivalence_of_precomp_of_fac h₀
  let : WeakEquivalence (r ≫ S.ι) := h₁ ▸ inferInstanceAs (WeakEquivalence (_ ≫ H))
  let : WeakEquivalence S.ι := (weakEquivalence_iff _).2
    (MorphismProperty.of_retract wf (mem_weakEquivalences _))
  let : Cofibration S.ι := mono_cof inferInstance
  exact ⟨(fibration_iff _).2 (MorphismProperty.of_retract fr (mem_fibrations _)), mem_trivialCofibrations _⟩

end MinimalModelClosure

namespace RetractionExtension

open CellAttachment

variable {A : Type u} [Category.{v} A] [ModelCategory (Aᵒᵖ ⥤ Type (max w v))]
  (E : EilenbergZilber A) (I : RelativeCylinderData (Aᵒᵖ ⥤ Type (max w v)))
  [PreservesColimitsOfShape WalkingSpan I.cylinder]
  [PreservesColimitsOfShape (Discrete WalkingPair) I.cylinder]
  (mono_cof : ∀ {U V : Aᵒᵖ ⥤ Type (max w v)} {f : U ⟶ V}, Mono f → Cofibration f)
  {F : Aᵒᵖ ⥤ Type (max w v)} [IsFibrant F] (S T : Subfunctor F)

set_option backward.isDefEq.respectTransparency false in
include mono_cof in
theorem extendRetractionOverCell {a : A} (x : F.obj (op a))
    (hn : E.Nondegenerate F x) (hx : x ∉ T.obj (op a))
    (q : (E.boundary a).uliftFunctor.{w} ⟶ T.toFunctor)
    (hq : q ≫ T.ι = (E.boundary a).uliftFunctorInclusion ≫ characteristic x)
    (r : T.toFunctor ⟶ S.toFunctor) (H : I.cylinder.obj T.toFunctor ⟶ F)
    (h₀ : I.endpoint₀.app T.toFunctor ≫ H = T.ι)
    (h₁ : I.endpoint₁.app T.toFunctor ≫ H = r ≫ S.ι)
    (repr : ∀ (y₀ : F.obj (op a)) (q₀ : (E.boundary a).uliftFunctor.{w} ⟶ S.toFunctor),
      q₀ ≫ S.ι = (E.boundary a).uliftFunctorInclusion ≫ characteristic y₀ →
      ∃ y : S.toFunctor.obj (op a), E.SectionBoundaryHomotopic I y₀ y.1) :
    let U := enlarged T x
    ∃ (R : U.toFunctor ⟶ S.toFunctor) (G : I.cylinder.obj U.toFunctor ⟶ F),
      inclusion T x ≫ R = r ∧ I.cylinder.map (inclusion T x) ≫ G = H ∧
      I.endpoint₀.app U.toFunctor ≫ G = U.ι ∧ I.endpoint₁.app U.toFunctor ≫ G = R ≫ S.ι := by
  let B := uliftYoneda.{w}.obj a
  let D := (E.boundary a).uliftFunctor.{w}
  let j : D ⟶ B := (E.boundary a).uliftFunctorInclusion
  let J := I.cylinder
  let e₀ := I.endpoint₀
  let e₁ := I.endpoint₁
  let ell := J.map q ≫ H
  have comp : e₀.app D ≫ ell = j ≫ characteristic x := by
    have hn : q ≫ e₀.app T.toFunctor = e₀.app D ≫ J.map q := e₀.naturality q
    calc
      _ = (e₀.app D ≫ J.map q) ≫ H := (Category.assoc _ _ _).symm
      _ = (q ≫ e₀.app T.toFunctor) ≫ H := hn.symm =≫ H
      _ = q ≫ T.ι := (Category.assoc _ _ _).trans (q ≫= h₀)
      _ = _ := hq
  let : Mono j := inferInstanceAs (Mono (E.boundary a).uliftFunctorInclusion.{w})
  obtain ⟨Ht, hHt₀, hHtj⟩ := exists_homotopy_from_initial_endpoint I mono_cof j ell (characteristic x) comp
  let m := e₁.app B ≫ Ht
  let y₀ := uliftYonedaEquiv m
  have hm : characteristic y₀ = m := Equiv.symm_apply_apply uliftYonedaEquiv _
  have em : j ≫ m = e₁.app D ≫ ell := by
    have he : j ≫ e₁.app B = e₁.app D ≫ J.map j := e₁.naturality j
    exact (Category.assoc _ _ _).symm.trans
      ((he =≫ Ht).trans ((Category.assoc _ _ _).trans (e₁.app D ≫= hHtj)))
  have fac : (q ≫ r) ≫ S.ι = j ≫ characteristic y₀ := by
    have hn : q ≫ e₁.app T.toFunctor = e₁.app D ≫ J.map q := e₁.naturality q
    calc
      _ = q ≫ r ≫ S.ι := Category.assoc _ _ _
      _ = q ≫ e₁.app T.toFunctor ≫ H := q ≫= h₁.symm
      _ = (e₁.app D ≫ J.map q) ≫ H := (Category.assoc _ _ _).symm.trans (hn =≫ H)
      _ = e₁.app D ≫ ell := Category.assoc _ _ _
      _ = _ := em.symm.trans (j ≫= hm.symm)
  obtain ⟨y, hb, K, hK₀, hK₁, hKj⟩ := repr y₀ (q ≫ r) fac
  let yc : B ⟶ S.toFunctor := uliftYonedaEquiv.symm y
  have hyc : yc ≫ S.ι = characteristic y.1 := uliftYonedaEquiv_symm_comp y S.ι
  have py : q ≫ r = j ≫ yc := by
    apply (cancel_mono S.ι).mp
    exact fac.trans (hb.trans ((j ≫= hyc.symm).trans (Category.assoc _ _ _).symm))
  have hKⱼ : J.map j ≫ K = I.projection.app D ≫ e₁.app D ≫ ell := by
    calc
      _ = I.projection.app D ≫ j ≫ characteristic y₀ := hKj
      _ = I.projection.app D ≫ j ≫ m := I.projection.app D ≫= (j ≫= hm)
      _ = _ := I.projection.app D ≫= em
  obtain ⟨L, hL₀, hL₁, hLj⟩ := exists_append_homotopy_with_moving_boundary I mono_cof j Ht K ell hHtj
    (hK₀.trans hm) hKⱼ
  let U := enlarged T x
  let i : T.toFunctor ⟶ U.toFunctor := inclusion T x
  let b : B ⟶ U.toFunctor := attached T x
  let p : IsPushout q j i b := CellAttachment.isPushout E T x q hq hn hx
  let R : U.toFunctor ⟶ S.toFunctor := p.desc r yc py
  let G : J.obj U.toFunctor ⟶ F := (p.map J).desc H L hLj.symm
  have ri : i ≫ R = r := p.inl_desc r yc py
  have rb : b ≫ R = yc := p.inr_desc r yc py
  have gi : J.map i ≫ G = H := (p.map J).inl_desc H L hLj.symm
  have gb : J.map b ≫ G = L := (p.map J).inr_desc H L hLj.symm
  have hstart : e₀.app B ≫ L = characteristic x := hL₀.trans hHt₀
  have hstop : e₁.app B ≫ L = yc ≫ S.ι := hL₁.trans (hK₁.trans hyc.symm)
  have face {V : Aᵒᵖ ⥤ Type (max w v)} (k : V ⟶ U.toFunctor)
      (e : 𝟭 _ ⟶ J) : k ≫ e.app U.toFunctor ≫ G = e.app V ≫ J.map k ≫ G := by
    have he : k ≫ e.app U.toFunctor = e.app V ≫ J.map k := e.naturality k
    exact (Category.assoc _ _ _).symm.trans ((he =≫ G).trans (Category.assoc _ _ _))
  refine ⟨R, G, ri, gi, ?_, ?_⟩
  · apply p.hom_ext
    · exact (face i e₀).trans ((e₀.app _ ≫= gi).trans (h₀.trans (Subfunctor.homOfLe_ι _).symm))
    · exact (face b e₀).trans ((e₀.app _ ≫= gb).trans (hstart.trans (Subfunctor.lift_ι _ _).symm))
  · apply p.hom_ext
    · exact (face i e₁).trans ((e₁.app _ ≫= gi).trans
        (h₁.trans ((ri.symm =≫ S.ι).trans (Category.assoc _ _ _))))
    · exact (face b e₁).trans ((e₁.app _ ≫= gb).trans
        (hstop.trans ((rb.symm =≫ S.ι).trans (Category.assoc _ _ _))))

end RetractionExtension

open CellAttachment DirectedUnion MinimalModelClosure RetractionExtension

variable {A : Type u} [Category.{v} A] [ModelCategory (Aᵒᵖ ⥤ Type (max w v))]
  (I : RelativeCylinderData (Aᵒᵖ ⥤ Type (max w v)))
  {F : Aᵒᵖ ⥤ Type (max w v)} (S : Subfunctor F)

structure Stage where
  carrier : Subfunctor F
  contains : S ≤ carrier
  retraction : carrier.toFunctor ⟶ S.toFunctor
  homotopy : I.cylinder.obj carrier.toFunctor ⟶ F
  retracts : Subfunctor.homOfLe contains ≫ retraction = 𝟙 S.toFunctor
  start : I.endpoint₀.app carrier.toFunctor ≫ homotopy = carrier.ι
  stop : I.endpoint₁.app carrier.toFunctor ≫ homotopy = retraction ≫ S.ι
  fixed : I.cylinder.map (Subfunctor.homOfLe contains) ≫ homotopy = I.projection.app S.toFunctor ≫ S.ι

omit [ModelCategory (Aᵒᵖ ⥤ Type (max w v))] in
private theorem homOfLe_id {T : Subfunctor F} :
    Subfunctor.homOfLe (le_refl T) = 𝟙 T.toFunctor := rfl

omit [ModelCategory (Aᵒᵖ ⥤ Type (max w v))] in
private theorem homOfLe_comp {T U V : Subfunctor F} (h : T ≤ U) (k : U ≤ V) :
    Subfunctor.homOfLe h ≫ Subfunctor.homOfLe k = Subfunctor.homOfLe (h.trans k) := rfl

instance : LE (Stage I S) where
  le x y := ∃ h : x.carrier ≤ y.carrier,
    Subfunctor.homOfLe h ≫ y.retraction = x.retraction ∧
    I.cylinder.map (Subfunctor.homOfLe h) ≫ y.homotopy = x.homotopy

instance : Preorder (Stage I S) where
  le_refl x := ⟨le_rfl, by rw [homOfLe_id, Category.id_comp],
    by rw [homOfLe_id, I.cylinder.map_id]; exact Category.id_comp _⟩
  le_trans x y z := by
    rintro ⟨h, h₁, h₂⟩ ⟨k, k₁, k₂⟩
    refine ⟨h.trans k, ?_, ?_⟩
    · rw [← homOfLe_comp h k, Category.assoc, k₁, h₁]
    · rw [← homOfLe_comp h k, Functor.map_comp, Category.assoc, k₂, h₂]

private theorem carrier_mono : Monotone (Stage.carrier (I := I) (S := S)) :=
  fun _ _ h => h.choose

private def seed : Stage I S where
  carrier := S
  contains := le_rfl
  retraction := 𝟙 _
  homotopy := I.projection.app _ ≫ S.ι
  retracts := by rw [homOfLe_id, Category.id_comp]
  start := by rw [← Category.assoc, I.endpoint₀_projection]; exact Category.id_comp _
  stop := by rw [← Category.assoc, I.endpoint₁_projection]
  fixed := by rw [homOfLe_id, I.cylinder.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_isMaxStage
    [PreservesColimitsOfSize.{max u v w, max u v w} I.cylinder] :
    ∃ M : Stage I S, IsMax M := by
  classical
  let : Nonempty (Stage I S) := ⟨seed I S⟩
  apply zorn_le_nonempty
  intro chain hchain hne
  let : Nonempty chain := ⟨hne.choose, hne.choose_spec⟩
  let : IsDirectedOrder chain := ⟨fun x y => by
    rcases hchain.total x.2 y.2 with h | h
    · exact ⟨y, h, le_rfl⟩
    · exact ⟨x, le_rfl, h⟩⟩
  let T (j : chain) := j.1.carrier
  have hT : Monotone T := fun _ _ h => carrier_mono I S h
  have hST : ∀ j : chain, S ≤ T j := fun j => j.1.contains
  have rcomp (j k : chain) (f : j ⟶ k) :
      (diagram T hT).map f ≫ k.1.retraction = j.1.retraction :=
    (leOfHom f).choose_spec.1
  have hcomp (j k : chain) (f : j ⟶ k) :
      I.cylinder.map ((diagram T hT).map f) ≫ k.1.homotopy = j.1.homotopy :=
    (leOfHom f).choose_spec.2
  obtain ⟨R, G, hr, h₀, h₁, hfix, hrG⟩ := glueRelativeRetractions T hT I S hST
    (fun j => j.1.retraction) (fun j => j.1.homotopy) (fun j => j.1.retracts)
    (fun j => j.1.start) (fun j => j.1.stop) (fun j => j.1.fixed) rcomp hcomp
  let B : Stage I S :=
    ⟨⨆ j, T j, (hST (Classical.arbitrary chain)).trans (le_iSup T _), R, G, hr, h₀, h₁, hfix⟩
  exact ⟨B, fun j hj => ⟨le_iSup T ⟨j, hj⟩, hrG ⟨j, hj⟩⟩⟩

variable (E : EilenbergZilber A) [IsFibrant F]
  (mono_cof : ∀ {U V : Aᵒᵖ ⥤ Type (max w v)} {f : U ⟶ V}, Mono f → Cofibration f)
  [PreservesColimitsOfSize.{max u v w, max u v w} I.cylinder]

set_option backward.isDefEq.respectTransparency false in
include mono_cof in
private theorem maximalCarrier_eq_top (M : Stage I S) (hM : IsMax M)
    (repr : ∀ (a : A) (x : F.obj (op a)) (q : (E.boundary a).uliftFunctor.{w} ⟶ S.toFunctor),
      q ≫ S.ι = (E.boundary a).uliftFunctorInclusion ≫ characteristic x →
      ∃ y : S.toFunctor.obj (op a), E.SectionBoundaryHomotopic I x y.1) :
    M.carrier = ⊤ := by
  classical
  by_contra hMtop
  obtain ⟨a, x, hn, hx, hbelow⟩ := exists_least_missing_nondegenerate E M.carrier hMtop
  obtain ⟨q, hq⟩ := boundaryFactors_of_minimal_missing_degree E M.carrier x hbelow
  obtain ⟨r, H, hr, hH, h₀, h₁⟩ := extendRetractionOverCell E I mono_cof S M.carrier x hn hx q hq
    M.retraction M.homotopy M.start M.stop (repr a)
  have inc : M.carrier ≤ enlarged M.carrier x := le_sup_left
  change Subfunctor.homOfLe inc ≫ r = M.retraction at hr
  change I.cylinder.map (Subfunctor.homOfLe inc) ≫ H = M.homotopy at hH
  have hS : S ≤ enlarged M.carrier x := M.contains.trans inc
  have hsplit : Subfunctor.homOfLe hS ≫ r = 𝟙 S.toFunctor := by
    rw [← homOfLe_comp M.contains inc, Category.assoc, hr, M.retracts]
  have hfix : I.cylinder.map (Subfunctor.homOfLe hS) ≫ H =
      I.projection.app S.toFunctor ≫ S.ι := by
    rw [← homOfLe_comp M.contains inc, I.cylinder.map_comp, Category.assoc, hH, M.fixed]
  let N : Stage I S := ⟨enlarged M.carrier x, hS, r, H, hsplit, h₀, h₁, hfix⟩
  have hMN : M ≤ N := ⟨inc, hr, hH⟩
  exact (not_le_of_gt (lt_enlarged M.carrier x hx)) ((carrier_mono I S) (hM hMN))

set_option backward.isDefEq.respectTransparency false in
include mono_cof in
/-- Cisinski 5.1.7, with the retraction and the homotopy fixed on the resulting minimal subpresheaf. -/
public theorem exists_minimalModel_with_relativeDeformationRetraction :
    ∃ (S' : Subfunctor F) (r : F ⟶ S'.toFunctor) (H : I.cylinder.obj F ⟶ F),
      IsFibrant S'.toFunctor ∧ trivialCofibrations _ S'.ι ∧
      (∀ (a : A) (x y : S'.toFunctor.obj (op a)), E.SectionBoundaryHomotopic I x y → x = y) ∧
      S'.ι ≫ r = 𝟙 S'.toFunctor ∧ I.endpoint₀.app F ≫ H = 𝟙 F ∧
      I.endpoint₁.app F ≫ H = r ≫ S'.ι ∧
      I.cylinder.map S'.ι ≫ H = I.projection.app S'.toFunctor ≫ S'.ι := by
  obtain ⟨S', hS', repr⟩ := E.exists_maximalThin_with_boundaryRepresentatives I (F := F) mono_cof
  obtain ⟨M, hM⟩ := exists_isMaxStage I S'
  have htop := maximalCarrier_eq_top I S' E mono_cof M hM repr
  have hin : IsIso M.carrier.ι := by
    rw [htop]
    infer_instance
  let r : F ⟶ S'.toFunctor := inv M.carrier.ι ≫ M.retraction
  let H : I.cylinder.obj F ⟶ F := I.cylinder.map (inv M.carrier.ι) ≫ M.homotopy
  have eqInclusion : S'.ι ≫ inv M.carrier.ι = Subfunctor.homOfLe M.contains := by
    apply (cancel_mono M.carrier.ι).mp
    rw [Subfunctor.homOfLe_ι, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hr : S'.ι ≫ r = 𝟙 S'.toFunctor := by
    dsimp [r]
    rw [← Category.assoc, eqInclusion, M.retracts]
  have h₀ : I.endpoint₀.app F ≫ H = 𝟙 F := by
    dsimp [H]
    rw [← Category.assoc, ← I.endpoint₀.naturality, Functor.id_map, Category.assoc, M.start, IsIso.inv_hom_id]
  have h₁ : I.endpoint₁.app F ≫ H = r ≫ S'.ι := by
    dsimp [H, r]
    rw [← Category.assoc, ← I.endpoint₁.naturality, Functor.id_map, Category.assoc, M.stop, Category.assoc]
  have hfix : I.cylinder.map S'.ι ≫ H = I.projection.app S'.toFunctor ≫ S'.ι := by
    dsimp [H]
    rw [← I.cylinder.map_comp_assoc, eqInclusion, M.fixed]
  have hclose := inclusion_is_trivialCofibration_of_deformationRetract I S' mono_cof r H hr h₀ h₁
  exact ⟨S', r, H, hclose.1, hclose.2, fun _ x y => eq_of_internal_boundaryHomotopy E I S' hS'.prop x y,
    hr, h₀, h₁, hfix⟩


include mono_cof in
/-- Every fibrant Eilenberg–Zilber presheaf contains a fibrant minimal subpresheaf
whose inclusion is a trivial cofibration. Minimality is stated for the actual representable maps. -/
public theorem exists_minimalModel :
    ∃ S' : Subfunctor F, IsFibrant S'.toFunctor ∧ trivialCofibrations _ S'.ι ∧
      ∀ (a : A) (x y : uliftYoneda.{w}.obj a ⟶ S'.toFunctor),
        I.BoundaryHomotopic (E.boundary a).uliftFunctorInclusion x y → x = y := by
  obtain ⟨S', _, _, hf, ht, he, _⟩ :=
    exists_minimalModel_with_relativeDeformationRetraction I E (F := F) mono_cof
  refine ⟨S', hf, ht, fun a x y h => uliftYonedaEquiv.injective (he a _ _ ?_)⟩
  simpa only [EilenbergZilber.SectionBoundaryHomotopic, Equiv.symm_apply_apply] using h

end LeanFormalizations.EilenbergZilber
