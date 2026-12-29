module

public import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import all LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction
public import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Comma

/-!
# Relative comparisons for simplicial mapping paths

The mapping-path construction uses the actual interval cotensor and
pullback at its initial endpoint. On a commutative square it has two
relative comparisons, over the original source and target. These provide
the fibrational comparisons needed for the mapping-path argument with
inverse diagrams in the corrected relative extension proof of HTT A.3.2.24.

Upstreamed from the independently reviewed HTT Book stack at
`6fb00e15f2bdfc6c853ba3f1f26b6d16245ef6c4`, for the native Shared lock.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory HomotopicalAlgebra Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoint_postcomp curry_arrowEndpoint
  leftCylinderEndpoint endpointPair endpointInclusion discreteEndpoint discreteEndpoint_hom_ext
  discreteEndpoint_whisker_endpointInclusion initialVertexHornIso initialVertexHornIso_hom_ι)
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace LeanFormalizations.Quasicategories.SimplicialMappingPath

noncomputable section

/-- The simplicial set of paths, with the actual interval internal hom. -/
abbrev paths (Y : SSet.{u}) := (ihom (Δ[1] : SSet.{u})).obj Y

/-- The mapping-path pullback of a map at the initial endpoint. -/
abbrev obj {X Y : SSet.{u}} (f : X ⟶ Y) := pullback (arrowEndpoint Y 0) f

/-- The original path in the mapping-path pullback. -/
abbrev path {X Y : SSet.{u}} (f : X ⟶ Y) : obj f ⟶ paths Y := pullback.fst (arrowEndpoint Y 0) f

/-- The original source projection. -/
abbrev source {X Y : SSet.{u}} (f : X ⟶ Y) : obj f ⟶ X := pullback.snd (arrowEndpoint Y 0) f

/-- The other projection evaluates the original path at its terminal endpoint. -/
def target {X Y : SSet.{u}} (f : X ⟶ Y) : obj f ⟶ Y := path f ≫ arrowEndpoint Y 1

lemma path_initial {X Y : SSet.{u}} (f : X ⟶ Y) : path f ≫ arrowEndpoint Y 0 = source f ≫ f :=
  pullback.condition

/-- The constant path at an arbitrary original simplex. -/
def constantPath (Y : SSet.{u}) : Y ⟶ paths Y := curry (snd (Δ[1] : SSet.{u}) Y)

@[simp, reassoc (attr := simp)] theorem constantPath_endpoint (Y : SSet.{u}) (i : Fin 2) :
    constantPath Y ≫ arrowEndpoint Y i = 𝟙 Y := by
  rw [constantPath, curry_arrowEndpoint]
  exact lift_snd _ _

/-- The original map into the mapping-path object is the constant-path inclusion. -/
def inclusion {X Y : SSet.{u}} (f : X ⟶ Y) : X ⟶ obj f :=
  pullback.lift (f ≫ constantPath Y) (𝟙 X) (by simp)

@[simp, reassoc (attr := simp)] theorem inclusion_source {X Y : SSet.{u}} (f : X ⟶ Y) : inclusion f ≫ source f = 𝟙 X :=
  pullback.lift_snd ..

@[simp, reassoc (attr := simp)] theorem inclusion_path {X Y : SSet.{u}} (f : X ⟶ Y) : inclusion f ≫ path f = f ≫ constantPath Y :=
  pullback.lift_fst ..

@[simp, reassoc (attr := simp)] theorem inclusion_target {X Y : SSet.{u}} (f : X ⟶ Y) : inclusion f ≫ target f = f := by
  rw [target, ← Category.assoc, inclusion_path, Category.assoc, constantPath_endpoint, Category.comp_id]

/-- The original mapping-path map of an actual commutative square. -/
def map {f g : Arrow SSet.{u}} (a : f ⟶ g) : obj f.hom ⟶ obj g.hom :=
  pullback.lift (path f.hom ≫ (ihom (Δ[1] : SSet.{u})).map a.right)
    (source f.hom ≫ a.left) (by
      rw [Category.assoc, arrowEndpoint_postcomp, ← Category.assoc, path_initial,
        Category.assoc, Category.assoc, Arrow.w])

@[simp, reassoc (attr := simp)] theorem map_path {f g : Arrow SSet.{u}} (a : f ⟶ g) :
    map a ≫ path g.hom = path f.hom ≫ (ihom (Δ[1] : SSet.{u})).map a.right := pullback.lift_fst ..

@[simp, reassoc (attr := simp)] theorem map_source {f g : Arrow SSet.{u}} (a : f ⟶ g) :
    map a ≫ source g.hom = source f.hom ≫ a.left := pullback.lift_snd ..

@[simp, reassoc (attr := simp)] theorem map_target {f g : Arrow SSet.{u}} (a : f ⟶ g) :
    map a ≫ target g.hom = target f.hom ≫ a.right := by
  rw [target, ← Category.assoc, map_path, Category.assoc, arrowEndpoint_postcomp, ← Category.assoc]
  rfl

/-- Mapping paths are functorial on the actual arrow category. -/
def functor : Arrow SSet.{u} ⥤ SSet.{u} where
  obj f := obj f.hom
  map a := map a
  map_id f := by
    apply pullback.hom_ext <;> simp
  map_comp a b := by
    apply pullback.hom_ext <;> simp [Functor.map_comp]

/-- The source projection is natural on arrows. -/
def sourceNat : functor.{u} ⟶ Arrow.leftFunc where
  app f := source f.hom
  naturality _ _ a := map_source a

/-- The terminal path endpoint is natural on arrows. -/
def targetNat : functor.{u} ⟶ Arrow.rightFunc where
  app f := target f.hom
  naturality _ _ a := map_target a

/-- The original path projection is natural on arrows. -/
def pathNat : functor.{u} ⟶ Arrow.rightFunc ⋙ ihom (Δ[1] : SSet.{u}) where
  app f := path f.hom
  naturality _ _ a := map_path a

/-- Constant paths commute with a simplicial map. -/
@[reassoc] theorem constantPath_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    constantPath X ≫ (ihom (Δ[1] : SSet.{u})).map f = f ≫ constantPath Y := by
  rw [constantPath, ← curry_natural_right, constantPath, ← curry_natural_left, whiskerLeft_snd]

/-- The original constant-path inclusion is natural. -/
def inclusionNat : Arrow.leftFunc ⟶ functor.{u} where
  app f := inclusion f.hom
  naturality f g a := by
    change a.left ≫ inclusion g.hom = inclusion f.hom ≫ map a
    apply pullback.hom_ext
    · simp [constantPath_naturality, Arrow.w_assoc]
    · simp

/-- The comparison over the source projection for a commutative square. -/
def sourceComparison {f g : Arrow SSet.{u}} (a : f ⟶ g) :
    obj f.hom ⟶ pullback (source g.hom) a.left :=
  pullback.lift (map a) (source f.hom) (map_source a)

/-- The comparison over the terminal endpoint projection for a commutative square. -/
def targetComparison {f g : Arrow SSet.{u}} (a : f ⟶ g) :
    obj f.hom ⟶ pullback (target g.hom) a.right :=
  pullback.lift (map a) (target f.hom) (map_target a)

@[simp, reassoc (attr := simp)] theorem sourceComparison_fst {f g : Arrow SSet.{u}} (a : f ⟶ g) :
    sourceComparison a ≫ pullback.fst _ _ = map a := pullback.lift_fst ..
@[simp, reassoc (attr := simp)] theorem sourceComparison_snd {f g : Arrow SSet.{u}} (a : f ⟶ g) :
    sourceComparison a ≫ pullback.snd _ _ = source f.hom := pullback.lift_snd ..
@[simp, reassoc (attr := simp)] theorem targetComparison_fst {f g : Arrow SSet.{u}} (a : f ⟶ g) :
    targetComparison a ≫ pullback.fst _ _ = map a := pullback.lift_fst ..
@[simp, reassoc (attr := simp)] theorem targetComparison_snd {f g : Arrow SSet.{u}} (a : f ⟶ g) :
    targetComparison a ≫ pullback.snd _ _ = target f.hom := pullback.lift_snd ..

section PathLifts

private abbrev initialFace : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ 1

private theorem initialFace_anodyne : anodyneExtensions initialFace.{u} := by
  change anodyneExtensions (stdSimplex.δ.{u} (1 : Fin 2))
  rw [← initialVertexHornIso_hom_ι]
  exact anodyneExtensions.comp_mem _ _ (anodyneExtensions.of_isIso _) (anodyneExtensions.horn_ι 0)

private theorem initialFace_whisker (T : SSet.{u}) :
    initialFace.{u} ▷ T = snd (Δ[0] : SSet.{u}) T ≫ leftCylinderEndpoint 0 T := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const]

private theorem initialBoundary {T Y : SSet.{u}} (p : T ⟶ paths Y) :
    initialFace.{u} ▷ T ≫ uncurry p = snd (Δ[0] : SSet.{u}) T ≫ p ≫ arrowEndpoint Y 0 := by
  rw [initialFace_whisker, Category.assoc, ← curry_arrowEndpoint, curry_uncurry]

private abbrev endpointFamily {T Y : SSet.{u}} (l r : T ⟶ Y) : endpointPair.{u} ⊗ T ⟶ Y :=
  LeanFormalizations.Quasicategories.assembleDiscreteEndpoints l r

@[simp] private theorem endpointFamily_false {T Y : SSet.{u}} (l r : T ⟶ Y) :
    discreteEndpoint false T ≫ endpointFamily l r = l :=
  LeanFormalizations.Quasicategories.discreteEndpoint_assemble_false l r

@[simp] private theorem endpointFamily_true {T Y : SSet.{u}} (l r : T ⟶ Y) :
    discreteEndpoint true T ≫ endpointFamily l r = r :=
  LeanFormalizations.Quasicategories.discreteEndpoint_assemble_true l r

private theorem endpointFamily_pre {A B Y : SSet.{u}} (i : A ⟶ B) (l r : B ⟶ Y) :
    endpointPair.{u} ◁ i ≫ endpointFamily l r = endpointFamily (i ≫ l) (i ≫ r) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨b⟩, t⟩
  cases b <;> rfl

private theorem endpointFamily_post {T Y Y' : SSet.{u}} (l r : T ⟶ Y) (v : Y ⟶ Y') :
    endpointFamily l r ≫ v = endpointFamily (l ≫ v) (r ≫ v) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨b⟩, t⟩
  cases b <;> rfl

private theorem bothBoundary {T Y : SSet.{u}} (p : T ⟶ paths Y) :
    endpointInclusion.{u} ▷ T ≫ uncurry p = endpointFamily (p ≫ arrowEndpoint Y 0) (p ≫ arrowEndpoint Y 1) := by
  apply discreteEndpoint_hom_ext
  · rw [← Category.assoc, discreteEndpoint_whisker_endpointInclusion, endpointFamily_false]
    change leftCylinderEndpoint 0 T ≫ uncurry p = _
    rw [← curry_arrowEndpoint, curry_uncurry]
  · rw [← Category.assoc, discreteEndpoint_whisker_endpointInclusion, endpointFamily_true]
    change leftCylinderEndpoint 1 T ≫ uncurry p = _
    rw [← curry_arrowEndpoint, curry_uncurry]

set_option backward.isDefEq.respectTransparency false in
/-- The lifted path has the specified restriction on its original endpoint
weight and the original image under a map of targets. -/
private theorem exists_relativePathLift {K A B Y Y' : SSet.{u}} (k : K ⟶ Δ[1])
    (i : A ⟶ B) (v : Y ⟶ Y')
    (hi : HasLiftingProperty i (Functor.PullbackObjObj.ofHasPullback internalHom k v).π)
    (p : A ⟶ paths Y) (q : B ⟶ paths Y') (e : K ⊗ B ⟶ Y)
    (hBoundary : k ▷ A ≫ uncurry p = K ◁ i ≫ e)
    (hParam : p ≫ (ihom (Δ[1] : SSet.{u})).map v = i ≫ q)
    (hCompat : e ≫ v = k ▷ B ≫ uncurry q) :
    ∃ t : B ⟶ paths Y, i ≫ t = p ∧ t ≫ (ihom (Δ[1] : SSet.{u})).map v = q ∧
      k ▷ B ≫ uncurry t = e := by
  let E := Functor.PullbackObjObj.ofHasPullback internalHom k v
  let b : B ⟶ E.pt := E.isPullback.lift (curry e) q (by
    apply uncurry_injective
    change uncurry (curry e ≫ (ihom K).map v) = uncurry (q ≫ (MonoidalClosed.pre k).app Y')
    rw [uncurry_natural_right, uncurry_curry, uncurry_pre_app, hCompat])
  have w : p ≫ E.π = i ≫ b := by
    apply E.hom_ext
    · rw [Category.assoc, E.π_fst, Category.assoc, E.isPullback.lift_fst]
      apply uncurry_injective
      change uncurry (p ≫ (MonoidalClosed.pre k).app Y) = uncurry (i ≫ curry e)
      rw [uncurry_pre_app, uncurry_natural_left, uncurry_curry]
      exact hBoundary
    · rw [Category.assoc, E.π_snd, Category.assoc, E.isPullback.lift_snd]
      exact hParam
  let square : CommSq p i E.π b := ⟨w⟩
  let : square.HasLift := hi.sq_hasLift square
  refine ⟨square.lift, square.fac_left, ?_, ?_⟩
  · have h := congrArg (· ≫ E.snd) square.fac_right
    simp only [Category.assoc, E.π_snd, b, E.isPullback.lift_snd] at h
    change square.lift ≫ (ihom (Δ[1] : SSet.{u})).map v = q at h
    exact h
  · have h := congrArg (· ≫ E.fst) square.fac_right
    rw [Category.assoc, E.π_fst] at h
    have h' : square.lift ≫ (MonoidalClosed.pre k).app Y = curry e :=
      h.trans (E.isPullback.lift_fst _ _ _)
    have he := congrArg uncurry h'
    rw [uncurry_pre_app, uncurry_curry] at he
    exact he

private theorem initialCotensor_rlp {Y Y' : SSet.{u}} (v : Y ⟶ Y') [Fibration v] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (Functor.PullbackObjObj.ofHasPullback internalHom initialFace.{u} v).π := by
  intro A B i hi
  let : Mono i := hi
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) initialFace.{u} i
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq]
  exact anodyneExtensions_pushoutObjObjι' sq initialFace_anodyne v ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_initialPathLift {A B Y Y' : SSet.{u}} (i : A ⟶ B) [Mono i]
    (v : Y ⟶ Y') [Fibration v] (p : A ⟶ paths Y) (q : B ⟶ paths Y') (l : B ⟶ Y)
    (h₀ : p ≫ arrowEndpoint Y 0 = i ≫ l)
    (hParam : p ≫ (ihom (Δ[1] : SSet.{u})).map v = i ≫ q)
    (hCompat : l ≫ v = q ≫ arrowEndpoint Y' 0) :
    ∃ t : B ⟶ paths Y, i ≫ t = p ∧ t ≫ (ihom (Δ[1] : SSet.{u})).map v = q ∧
      t ≫ arrowEndpoint Y 0 = l := by
  have hBoundary : initialFace.{u} ▷ A ≫ uncurry p = Δ[0] ◁ i ≫ snd Δ[0] B ≫ l := by
    rw [initialBoundary, h₀, whiskerLeft_snd_assoc]
  have hc : (snd (Δ[0] : SSet.{u}) B ≫ l) ≫ v = initialFace ▷ B ≫ uncurry q := by
    rw [Category.assoc, hCompat, initialBoundary]
  obtain ⟨t, ht, hv, he⟩ := exists_relativePathLift initialFace i v
    (initialCotensor_rlp v i inferInstance) p q (snd Δ[0] B ≫ l) hBoundary hParam hc
  rw [initialBoundary] at he
  let sec : B ⟶ (Δ[0] : SSet.{u}) ⊗ B := lift (stdSimplex.isTerminalObj₀.from B) (𝟙 B)
  have hs : sec ≫ snd Δ[0] B = 𝟙 B := lift_snd _ _
  have hsec := congrArg (sec ≫ ·) he
  rw [← Category.assoc, hs, Category.id_comp, ← Category.assoc, hs, Category.id_comp] at hsec
  exact ⟨t, ht, hv, hsec⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_bothPathLift {A B Y Y' : SSet.{u}} (i : A ⟶ B) (hi : anodyneExtensions i)
    (v : Y ⟶ Y') [Fibration v] (p : A ⟶ paths Y) (q : B ⟶ paths Y') (l r : B ⟶ Y)
    (h₀ : p ≫ arrowEndpoint Y 0 = i ≫ l) (h₁ : p ≫ arrowEndpoint Y 1 = i ≫ r)
    (hParam : p ≫ (ihom (Δ[1] : SSet.{u})).map v = i ≫ q)
    (hl : l ≫ v = q ≫ arrowEndpoint Y' 0) (hr : r ≫ v = q ≫ arrowEndpoint Y' 1) :
    ∃ t : B ⟶ paths Y, i ≫ t = p ∧ t ≫ (ihom (Δ[1] : SSet.{u})).map v = q ∧
      t ≫ arrowEndpoint Y 0 = l ∧ t ≫ arrowEndpoint Y 1 = r := by
  have hBoundary : endpointInclusion.{u} ▷ A ≫ uncurry p = endpointPair.{u} ◁ i ≫ endpointFamily l r := by
    rw [bothBoundary, h₀, h₁, endpointFamily_pre]
  have hc : endpointFamily l r ≫ v = endpointInclusion ▷ B ≫ uncurry q := by
    rw [endpointFamily_post, hl, hr, bothBoundary]
  let E := Functor.PullbackObjObj.ofHasPullback internalHom endpointInclusion.{u} v
  let : Fibration E.π := fibration_pullbackObjObjπ E
  obtain ⟨t, ht, hv, he⟩ := exists_relativePathLift endpointInclusion i v
    (hi E.π ((SSet.modelCategoryQuillen.fibration_iff _).1 inferInstance))
    p q (endpointFamily l r) hBoundary hParam hc
  rw [bothBoundary] at he
  have e₀ := congrArg (discreteEndpoint false B ≫ ·) he
  have e₁ := congrArg (discreteEndpoint true B ≫ ·) he
  simp only [endpointFamily_false] at e₀
  simp only [endpointFamily_true] at e₁
  exact ⟨t, ht, hv, e₀, e₁⟩

end PathLifts

set_option backward.isDefEq.respectTransparency false in
/-- If the square's target map is a Kan fibration, the relative comparison
of source projections lifts against every simplicial monomorphism. -/
theorem sourceComparison_rlp {f g : Arrow SSet.{u}} (a : f ⟶ g) [Fibration a.right] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (sourceComparison a) := by
  intro A B i hi
  let : Mono i := hi
  refine ⟨fun {t b} sq ↦ ?_⟩
  let x := b ≫ pullback.snd (source g.hom) a.left
  let m := b ≫ pullback.fst (source g.hom) a.left
  let p := t ≫ path f.hom
  let q := m ≫ path g.hom
  have hx : t ≫ source f.hom = i ≫ x := by
    have h := congrArg (· ≫ pullback.snd (source g.hom) a.left) sq.w
    simpa only [Category.assoc, sourceComparison_snd, x] using h
  have hm : t ≫ map a = i ≫ m := by
    have h := congrArg (· ≫ pullback.fst (source g.hom) a.left) sq.w
    simpa only [Category.assoc, sourceComparison_fst, m] using h
  have hsource : m ≫ source g.hom = x ≫ a.left := by
    simp only [m, x, Category.assoc, pullback.condition]
  have h₀ : p ≫ arrowEndpoint f.right 0 = i ≫ x ≫ f.hom := by
    change (t ≫ path f.hom) ≫ arrowEndpoint f.right 0 = _
    rw [Category.assoc, path_initial, ← Category.assoc, hx, Category.assoc]
  have hParam : p ≫ (ihom (Δ[1] : SSet.{u})).map a.right = i ≫ q := by
    change (t ≫ path f.hom) ≫ (ihom (Δ[1] : SSet.{u})).map a.right = i ≫ (m ≫ path g.hom)
    rw [Category.assoc, ← map_path, ← Category.assoc, hm, Category.assoc]
  have hCompat : (x ≫ f.hom) ≫ a.right = q ≫ arrowEndpoint g.right 0 := by
    calc
      _ = (x ≫ a.left) ≫ g.hom := by simp only [Category.assoc, Arrow.w]
      _ = (m ≫ source g.hom) ≫ g.hom := by rw [← hsource]
      _ = _ := by change _ = (m ≫ path g.hom) ≫ arrowEndpoint g.right 0
                  simp only [Category.assoc, path_initial]
  obtain ⟨z, hz, hv, hinit⟩ := exists_initialPathLift i a.right p q (x ≫ f.hom) h₀ hParam hCompat
  let l : B ⟶ obj f.hom := pullback.lift z x hinit
  have hlp : l ≫ path f.hom = z := pullback.lift_fst ..
  have hls : l ≫ source f.hom = x := pullback.lift_snd ..
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, hlp, hz]
    · rw [Category.assoc, hls, hx]
  · apply pullback.hom_ext
    · rw [Category.assoc, sourceComparison_fst]
      change l ≫ map a = m
      apply pullback.hom_ext
      · rw [Category.assoc, map_path, ← Category.assoc, hlp, hv]
      · rw [Category.assoc, map_source, ← Category.assoc, hls, hsource]
    · rw [Category.assoc, sourceComparison_snd, hls]

set_option backward.isDefEq.respectTransparency false in
/-- If both vertical maps of the square are Kan fibrations, its relative
comparison of the terminal endpoint projections is a Kan fibration. -/
theorem targetComparison_fibration {f g : Arrow SSet.{u}} (a : f ⟶ g)
    [Fibration a.left] [Fibration a.right] : Fibration (targetComparison a) := by
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  intro A B i hi
  have hi' : anodyneExtensions i := by
    intro U V p hp
    exact hp i hi
  refine ⟨fun {t b} sq ↦ ?_⟩
  let y := b ≫ pullback.snd (target g.hom) a.right
  let m := b ≫ pullback.fst (target g.hom) a.right
  let p := t ≫ path f.hom
  let q := m ≫ path g.hom
  have hy : t ≫ target f.hom = i ≫ y := by
    have h := congrArg (· ≫ pullback.snd (target g.hom) a.right) sq.w
    simpa only [Category.assoc, targetComparison_snd, y] using h
  have hm : t ≫ map a = i ≫ m := by
    have h := congrArg (· ≫ pullback.fst (target g.hom) a.right) sq.w
    simpa only [Category.assoc, targetComparison_fst, m] using h
  have hys : m ≫ target g.hom = y ≫ a.right := by
    simp only [m, y, Category.assoc, pullback.condition]
  have hxs : (t ≫ source f.hom) ≫ a.left = i ≫ m ≫ source g.hom := by
    rw [Category.assoc, ← map_source, ← Category.assoc, hm, Category.assoc]
  let sqX : CommSq (t ≫ source f.hom) i a.left (m ≫ source g.hom) := ⟨hxs⟩
  let : sqX.HasLift := ((SSet.modelCategoryQuillen.fibration_iff _).1 (show Fibration a.left from inferInstance) i hi).sq_hasLift sqX
  let x := sqX.lift
  have hx₀ : i ≫ x = t ≫ source f.hom := sqX.fac_left
  have hx₁ : x ≫ a.left = m ≫ source g.hom := sqX.fac_right
  have hl : p ≫ arrowEndpoint f.right 0 = i ≫ x ≫ f.hom := by
    change (t ≫ path f.hom) ≫ arrowEndpoint f.right 0 = _
    rw [Category.assoc, path_initial, ← Category.assoc, ← hx₀, Category.assoc]
  have hr : p ≫ arrowEndpoint f.right 1 = i ≫ y := hy
  have hParam : p ≫ (ihom (Δ[1] : SSet.{u})).map a.right = i ≫ q := by
    change (t ≫ path f.hom) ≫ (ihom (Δ[1] : SSet.{u})).map a.right = i ≫ (m ≫ path g.hom)
    rw [Category.assoc, ← map_path, ← Category.assoc, hm, Category.assoc]
  have hComp₀ : (x ≫ f.hom) ≫ a.right = q ≫ arrowEndpoint g.right 0 := by
    calc
      _ = (x ≫ a.left) ≫ g.hom := by simp only [Category.assoc, Arrow.w]
      _ = (m ≫ source g.hom) ≫ g.hom := by rw [hx₁]
      _ = _ := by change _ = (m ≫ path g.hom) ≫ arrowEndpoint g.right 0
                  simp only [Category.assoc, path_initial]
  have hComp₁ : y ≫ a.right = q ≫ arrowEndpoint g.right 1 := hys.symm
  obtain ⟨z, hz, hv, hinit, hend⟩ := exists_bothPathLift i hi' a.right p q (x ≫ f.hom) y
    hl hr hParam hComp₀ hComp₁
  let l : B ⟶ obj f.hom := pullback.lift z x hinit
  have hlp : l ≫ path f.hom = z := pullback.lift_fst ..
  have hls : l ≫ source f.hom = x := pullback.lift_snd ..
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, hlp, hz]
    · rw [Category.assoc, hls, hx₀]
  · apply pullback.hom_ext
    · rw [Category.assoc, targetComparison_fst]
      change l ≫ map a = m
      apply pullback.hom_ext
      · rw [Category.assoc, map_path, ← Category.assoc, hlp, hv]
      · rw [Category.assoc, map_source, ← Category.assoc, hls, hx₁]
    · rw [Category.assoc, targetComparison_snd, target, ← Category.assoc, hlp, hend]

section Limits

variable {J : Type w} [Category.{v} J]

set_option backward.isDefEq.respectTransparency false in
/-- A cone of mapping paths is limiting when the two original cones of
source and target objects are limiting. This is the actual cone comparison,
including its source and path projection equations. -/
def isLimit_mapCone_of_projections {D : J ⥤ Arrow SSet.{u}} (c : Cone D)
    (hs : IsLimit (Arrow.leftFunc.mapCone c)) (ht : IsLimit (Arrow.rightFunc.mapCone c)) :
    IsLimit (functor.mapCone c) := by
  let hp : IsLimit ((ihom (Δ[1] : SSet.{u})).mapCone (Arrow.rightFunc.mapCone c)) :=
    isLimitOfPreserves _ ht
  let sL (s : Cone (D ⋙ functor)) : Cone (D ⋙ Arrow.leftFunc) :=
    (Cone.postcompose (Functor.whiskerLeft D sourceNat)).obj s
  let pCone (s : Cone (D ⋙ functor)) : Cone ((D ⋙ Arrow.rightFunc) ⋙ ihom (Δ[1] : SSet.{u})) :=
    (Cone.postcompose (Functor.whiskerLeft D pathNat)).obj s
  have hw (s : Cone (D ⋙ functor)) : hp.lift (pCone s) ≫ arrowEndpoint c.pt.right 0 = hs.lift (sL s) ≫ c.pt.hom := by
    apply ht.hom_ext
    intro j
    change (hp.lift (pCone s) ≫ arrowEndpoint c.pt.right 0) ≫ (c.π.app j).right =
      (hs.lift (sL s) ≫ c.pt.hom) ≫ (c.π.app j).right
    calc
      _ = (hp.lift (pCone s) ≫ (ihom (Δ[1] : SSet.{u})).map (c.π.app j).right) ≫
          arrowEndpoint (D.obj j).right 0 := by
        simp only [Category.assoc, arrowEndpoint_postcomp]
        rfl
      _ = (s.π.app j ≫ path (D.obj j).hom) ≫ arrowEndpoint (D.obj j).right 0 := by
        rw [show hp.lift (pCone s) ≫ (ihom (Δ[1] : SSet.{u})).map (c.π.app j).right =
          s.π.app j ≫ path (D.obj j).hom from hp.fac (pCone s) j]
      _ = (s.π.app j ≫ source (D.obj j).hom) ≫ (D.obj j).hom := by simp only [Category.assoc, path_initial]
      _ = (hs.lift (sL s) ≫ (c.π.app j).left) ≫ (D.obj j).hom := by
        rw [show hs.lift (sL s) ≫ (c.π.app j).left = s.π.app j ≫ source (D.obj j).hom from hs.fac (sL s) j]
      _ = _ := by
        rw [Category.assoc, Category.assoc]
        exact congrArg (hs.lift (sL s) ≫ ·) (Arrow.w (c.π.app j))
  let lift (s : Cone (D ⋙ functor)) : s.pt ⟶ obj c.pt.hom :=
    pullback.lift (hp.lift (pCone s)) (hs.lift (sL s)) (hw s)
  have fac (s : Cone (D ⋙ functor)) (j : J) : lift s ≫ map (c.π.app j) = s.π.app j := by
    apply pullback.hom_ext
    · rw [Category.assoc, map_path, ← Category.assoc]
      change (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ _ = _
      rw [pullback.lift_fst]
      exact hp.fac (pCone s) j
    · rw [Category.assoc, map_source, ← Category.assoc]
      change (pullback.lift _ _ _ ≫ pullback.snd _ _) ≫ _ = _
      rw [pullback.lift_snd]
      exact hs.fac (sL s) j
  refine IsLimit.mk lift fac (fun s m hm ↦ ?_)
  apply pullback.hom_ext
  · apply hp.hom_ext
    intro j
    have h := hm j
    change m ≫ map (c.π.app j) = _ at h
    change (m ≫ path c.pt.hom) ≫ (ihom (Δ[1] : SSet.{u})).map (c.π.app j).right =
      (lift s ≫ path c.pt.hom) ≫ (ihom (Δ[1] : SSet.{u})).map (c.π.app j).right
    rw [Category.assoc, Category.assoc, ← map_path, ← Category.assoc, ← Category.assoc, h, fac s j]
  · apply hs.hom_ext
    intro j
    have h := hm j
    change m ≫ map (c.π.app j) = _ at h
    change (m ≫ source c.pt.hom) ≫ (c.π.app j).left = (lift s ≫ source c.pt.hom) ≫ (c.π.app j).left
    rw [Category.assoc, Category.assoc, ← map_source, ← Category.assoc, ← Category.assoc, h, fac s j]

end Limits

end
end LeanFormalizations.Quasicategories.SimplicialMappingPath
