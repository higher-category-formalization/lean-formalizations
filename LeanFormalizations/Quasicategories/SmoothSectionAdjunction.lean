module

public import LeanFormalizations.Quasicategories.SectionSpaceLimits
public import LeanFormalizations.Quasicategories.SimplicialDependentProduct
public import LeanFormalizations.Quasicategories.SmoothMaps
public import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import LeanFormalizations.Quasicategories.Cofinality

/-!
# Dependent products and smooth pullback of section-space tests

For the pullback/dependent-product adjunction in [HTT 4.1.2.8](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec1-cofinal.tex#L373-L409),
transpose an entire simplicial family, not just an ordinary map in the slice.
Smoothness enters only when the coefficient of a test must be right fibrant.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite MorphismProperty
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

namespace SectionAdjunction

variable {S X : SSet.{u}}

/-- Tensor a slice object by an external simplicial parameter. -/
abbrev shape (T : Over S) (K : SSet.{u}) : Over S := Over.mk (fst T.left K ≫ T.hom)

/-- Uncurry a simplicial family as an ordinary morphism in the slice. -/
def family (T Z : Over S) (K : SSet.{u}) : (K ⟶ sectionSpace Z.hom T.hom) ≃ (shape T K ⟶ Z) :=
  (sectionSpaceHomEquiv Z.hom T.hom K).trans
    { toFun := fun a ↦ Over.homMk a.val a.property
      invFun := fun a ↦ ⟨a.left, a.w⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private def param (T : Over S) {K L : SSet.{u}} (k : L ⟶ K) : shape T L ⟶ shape T K :=
  Over.homMk (T.left ◁ k) (by simp [shape])

private def restrict {T U : Over S} (i : T ⟶ U) (K : SSet.{u}) : shape T K ⟶ shape U K :=
  Over.homMk (i.left ▷ K) (by simp [shape])

private theorem family_param (T Z : Over S) {K L : SSet.{u}} (k : L ⟶ K)
    (h : K ⟶ sectionSpace Z.hom T.hom) : family T Z L (k ≫ h) = param T k ≫ family T Z K h :=
  Over.OverMorphism.ext (sectionSpaceHomEquiv_comp_parameter Z.hom T.hom h k)

private theorem family_restrict {T U : Over S} (Z : Over S) (i : T ⟶ U) {K : SSet.{u}}
    (h : K ⟶ sectionSpace Z.hom U.hom) :
    family T Z K (h ≫ (sectionSpaceFunctor Z.hom).map i.op) = restrict i K ≫ family U Z K h :=
  Over.OverMorphism.ext (sectionSpaceHomEquiv_comp_map Z.hom i h)

private theorem family_post (T : Over S) {Z W : Over S} (f : Z ⟶ W) {K : SSet.{u}}
    (h : K ⟶ sectionSpace Z.hom T.hom) :
    family T W K (h ≫ sectionSpacePostcompose Z.hom W.hom f.left f.w T.hom) =
      family T Z K h ≫ f := Over.OverMorphism.ext (sectionSpaceHomEquiv_comp_postcompose ..)

variable (p : X ⟶ S)

/-- Pulling a parametrized shape back keeps the same parameter. On underlying points
this is `((t,x),k) ↦ ((t,k),x)`, with `t` and `x` over the same point of `S`. -/
def pullbackShape (T : Over S) (K : SSet.{u}) :
    shape ((Over.pullback p).obj T) K ≅ (Over.pullback p).obj (shape T K) := by
  let f : pullback T.hom p ⊗ K ⟶ pullback (shape T K).hom p :=
    pullback.lift (pullback.fst T.hom p ▷ K) (fst _ K ≫ pullback.snd T.hom p) (by
      change _ ≫ fst T.left K ≫ T.hom = (_ ≫ _) ≫ p
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc, pullback.condition])
  let a := pullback.fst (shape T K).hom p
  let b := pullback.snd (shape T K).hom p
  let t : pullback (shape T K).hom p ⟶ pullback T.hom p := pullback.lift (a ≫ fst T.left K) b (by
    rw [Category.assoc]; exact pullback.condition (f := (shape T K).hom) (g := p))
  let g := lift t (a ≫ snd T.left K)
  refine Over.isoMk ⟨f, g, ?_, ?_⟩
    (show f ≫ b = fst _ K ≫ pullback.snd T.hom p from pullback.lift_snd ..)
  · apply CartesianMonoidalCategory.hom_ext
    · apply pullback.hom_ext <;> simp [f, g, t, a, b]
    · simp [f, g, a]
  · apply pullback.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [f, g, t, a, b]
    · simp [f, g, t, a, b]

private theorem pullbackShape_param (T : Over S) {K L : SSet.{u}} (k : L ⟶ K) :
    param ((Over.pullback p).obj T) k ≫ (pullbackShape p T K).hom =
      (pullbackShape p T L).hom ≫ (Over.pullback p).map (param T k) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [param, pullbackShape, shape]
  · simp [param, pullbackShape, shape]

private theorem pullbackShape_restrict {T U : Over S} (i : T ⟶ U) (K : SSet.{u}) :
    restrict ((Over.pullback p).map i) K ≫ (pullbackShape p U K).hom =
      (pullbackShape p T K).hom ≫ (Over.pullback p).map (restrict i K) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [restrict, pullbackShape, shape]
  · simp [restrict, pullbackShape, shape]

variable {p} {R : Over X ⥤ Over S} (adj : Over.pullback p ⊣ R) (Z : Over X)

/-- Transpose a `K`-family using the given ordinary adjunction on the `K`-tensored shape. -/
def transpose (T : Over S) (K : SSet.{u}) :
    (K ⟶ sectionSpace (R.obj Z).hom T.hom) ≃
      (K ⟶ sectionSpace Z.hom ((Over.pullback p).obj T).hom) :=
  (family T (R.obj Z) K).trans <| (adj.homEquiv _ Z).symm.trans <|
    ((pullbackShape p T K).symm.homCongr (Iso.refl Z)).trans (family _ Z K).symm

/-- The ordinary transpose evaluated on a pulled-back, parameterized shape. -/
theorem family_transpose (T : Over S) {K : SSet.{u}} (h : K ⟶ sectionSpace (R.obj Z).hom T.hom) :
    family _ Z K (transpose adj Z T K h) = (pullbackShape p T K).hom ≫
      (adj.homEquiv _ Z).symm (family T (R.obj Z) K h) := by
  simp [transpose, Iso.homCongr]

/-- Transposition is natural in the external parameter. -/
theorem transpose_param (T : Over S) {K L : SSet.{u}} (k : L ⟶ K)
    (h : K ⟶ sectionSpace (R.obj Z).hom T.hom) :
    transpose adj Z T L (k ≫ h) = k ≫ transpose adj Z T K h := by
  apply (family _ Z L).injective
  rw [family_transpose adj Z T, family_param T (R.obj Z) k h,
    adj.homEquiv_naturality_left_symm, family_param _ Z k (transpose adj Z T K h),
    family_transpose adj Z T, ← Category.assoc, ← pullbackShape_param p T k, Category.assoc]

private theorem transpose_restrict {T U : Over S} (i : T ⟶ U) {K : SSet.{u}}
    (h : K ⟶ sectionSpace (R.obj Z).hom U.hom) :
    transpose adj Z T K (h ≫ (sectionSpaceFunctor (R.obj Z).hom).map i.op) =
      transpose adj Z U K h ≫ (sectionSpaceFunctor Z.hom).map ((Over.pullback p).map i).op := by
  apply (family _ Z K).injective
  erw [family_transpose adj Z T, family_restrict (R.obj Z) i h, adj.homEquiv_naturality_left_symm,
    family_restrict Z ((Over.pullback p).map i) (transpose adj Z U K h), family_transpose adj Z U,
    ← Category.assoc, ← pullbackShape_restrict p i K, Category.assoc]

/-- The simplicial adjunction at the shape `T`, with no smoothness or fibrancy hypotheses. -/
def sectionIso (T : Over S) : sectionSpace (R.obj Z).hom T.hom ≅
    sectionSpace Z.hom ((Over.pullback p).obj T).hom :=
  Yoneda.ext _ _ (transpose adj Z T _) (transpose adj Z T _).symm
    (fun _ ↦ Equiv.symm_apply_apply ..) (fun _ ↦ Equiv.apply_symm_apply ..)
    (fun k h ↦ transpose_param adj Z T k h)

/-- On every parameter, the hom of the simplicial comparison acts by ordinary transposition. -/
theorem comp_sectionIso_hom (T : Over S) {K : SSet.{u}} (h : K ⟶ sectionSpace (R.obj Z).hom T.hom) :
    h ≫ (sectionIso adj Z T).hom = transpose adj Z T K h := by
  change h ≫ transpose adj Z T _ (𝟙 _) = _
  rw [← transpose_param, Category.comp_id]

/-- The isomorphism intertwines actual restriction maps in the varying shape. -/
def sectionNatIso :
    sectionSpaceFunctor (R.obj Z).hom ≅ (Over.pullback p).op ⋙ sectionSpaceFunctor Z.hom :=
  NatIso.ofComponents (fun T ↦ sectionIso adj Z T.unop) (by
    intro U T k
    have h := transpose_restrict adj Z k.unop (𝟙 _)
    erw [Category.id_comp, ← comp_sectionIso_hom, ← comp_sectionIso_hom, Category.id_comp] at h
    exact h)

/-- The simplicial comparison is also natural under postcomposition in the coefficient. -/
theorem sectionIso_postcompose {W : Over X} (f : Z ⟶ W) (T : Over S) :
    sectionSpacePostcompose _ _ (R.map f).left (R.map f).w T.hom ≫ (sectionIso adj W T).hom =
      (sectionIso adj Z T).hom ≫ sectionSpacePostcompose _ _ f.left f.w ((Over.pullback p).obj T).hom := by
  let a := sectionSpacePostcompose _ _ (R.map f).left (R.map f).w T.hom
  let h := 𝟙 (sectionSpace (R.obj Z).hom T.hom)
  have e : transpose adj W T _ (h ≫ a) = transpose adj Z T _ h ≫
      sectionSpacePostcompose _ _ f.left f.w ((Over.pullback p).obj T).hom := by
    apply (family _ W _).injective
    rw [family_transpose adj W T (h ≫ a), family_post T (R.map f) h,
      adj.homEquiv_naturality_right_symm (family T (R.obj Z) _ h) f,
      family_post ((Over.pullback p).obj T) f (transpose adj Z T _ h),
      family_transpose adj Z T h, Category.assoc]
  erw [Category.id_comp, ← comp_sectionIso_hom, ← comp_sectionIso_hom, Category.id_comp] at e
  exact e

include adj in
/-- Dependent product along a smooth map takes right-fibrant coefficients over `X` to
right-fibrant coefficients over `S`. Only the horn lifting class is used. -/
theorem rightFibrations_obj (hp : smoothMaps p) (hz : rightFibrations Z.hom) :
    rightFibrations (R.obj Z).hom := by
  intro A B j hj
  refine ⟨fun {a b} sq ↦ ?_⟩
  let F := Over.pullback p
  let i : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j rfl
  let a' : Over.mk (j ≫ b) ⟶ R.obj Z := Over.homMk a sq.w
  let t := (adj.homEquiv _ Z).symm a'
  have hi : rightAnodyneExtensions (F.map i).left := hp i (rightHornInclusions.le_llp_rlp j hj)
  have s : CommSq t.left (F.map i).left Z.hom (F.obj (Over.mk b)).hom :=
    ⟨(Over.w t).trans (Over.w (F.map i)).symm⟩
  obtain ⟨l⟩ := ((hi Z.hom hz).sq_hasLift s).exists_lift
  let m : F.obj (Over.mk b) ⟶ Z := Over.homMk l.l l.fac_right
  let d := (adj.homEquiv _ Z) m
  have e : i ≫ d = a' := by
    change i ≫ (adj.homEquiv _ Z) m = a'
    rw [← adj.homEquiv_naturality_left, ← Equiv.eq_symm_apply]
    exact Over.OverMorphism.ext l.fac_left
  exact CommSq.HasLift.mk' ⟨d.left, congrArg Over.Hom.left e, d.w⟩

end SectionAdjunction

/-- Fixed-base mapping test: precompose into every right-fibrant coefficient of the
same slice. This is not a definition of a model structure. -/
def sectionTestEquivalences (S : SSet.{u}) : MorphismProperty (Over S) := fun _ _ i ↦
  ∀ (E : Over S), rightFibrations E.hom →
    HasSimplicialHomotopyInverse ((sectionSpaceFunctor E.hom).map i.op)

/-- Smooth pullback preserves fixed-base mapping tests, including tests by coefficients
that do not descend from the original base (the mapping-test step toward HTT 4.1.2.8). -/
theorem sectionTestEquivalences_pullback {X S : SSet.{u}} {p : X ⟶ S} (hp : smoothMaps p)
    {A B : Over S} {i : A ⟶ B} (hi : sectionTestEquivalences S i) :
    sectionTestEquivalences X ((Over.pullback p).map i) := by
  let F := Over.pullback p
  let : F.IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint p
  let R := F.rightAdjoint
  let adj : F ⊣ R := Adjunction.ofIsLeftAdjoint F
  intro Z hz
  have hr := SectionAdjunction.rightFibrations_obj adj Z hp hz
  let e := SectionAdjunction.sectionNatIso adj Z
  let : SSet.KanComplex ((sectionSpaceFunctor (R.obj Z).hom).obj (op A)) :=
    kanComplex_sectionSpace_right hr _
  let : SSet.KanComplex ((sectionSpaceFunctor (R.obj Z).hom).obj (op B)) :=
    kanComplex_sectionSpace_right hr _
  let : SSet.KanComplex ((sectionSpaceFunctor Z.hom).obj (op (F.obj A))) :=
    kanComplex_sectionSpace_right hz _
  let : SSet.KanComplex ((sectionSpaceFunctor Z.hom).obj (op (F.obj B))) :=
    kanComplex_sectionSpace_right hz _
  exact hasSimplicialHomotopyInverse_of_iso_square ((sectionSpaceFunctor (R.obj Z).hom).map i.op)
    ((sectionSpaceFunctor Z.hom).map (F.map i).op) ((e.app (op B)).hom) ((e.app (op A)).hom)
    (e.hom.naturality i.op) (hi (R.obj Z) hr)

/-- After any Cartesian change of a smooth map, test the arrow over the *new* base. -/
theorem sectionTestEquivalences_pullback_of_isPullback {X S X' S' : SSet.{u}}
    {u : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {v : S' ⟶ S}
    (sq : IsPullback u p' p v) (hp : smoothMaps p) {A B : Over S'} {i : A ⟶ B}
    (hi : sectionTestEquivalences S' i) : sectionTestEquivalences X' ((Over.pullback p').map i) :=
  sectionTestEquivalences_pullback (smoothMaps_of_isPullback sq hp) hi

end

end LeanFormalizations.Quasicategories
