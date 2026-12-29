module

public import LeanFormalizations.Quasicategories.SimplicialWalkingArrow
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

/-!
# Mapping spaces of simplicial categories with a fixed object function

In the [preliminaries to HTT A.3.2.26](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap0-appendix.tex#L3430-L3450),
the objects of a powered category do not vary with the simplicial parameter.
For an object function `φ : C → D`, a simplex of `space φ` acts on every hom of `C`
and preserves composition at each parameter value. `represent` identifies a map from `K`
into this space with an enriched functor into `power K D` whose object function is `φ`.
On each hom this identification exchanges the parameter and the arrow under currying.

For the walking arrow with forward hom `S`, evaluation on that hom gives the isomorphism
`walkingArrowIso`. Restricting the walking hom by `i` is internal-hom precomposition by
`i`; applying an enriched functor to the target is internal-hom postcomposition. These
are the legs used in the generating case of the lemma.
-/

public section

open CategoryTheory MonoidalCategory EnrichedCategory Opposite
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace

open RightMappingComparison

variable {C D : SCat.{u}} (φ : C → D)

/-- A parameter-dependent action on the homs, preserving units and composition at the
same parameter simplex. `HomObj` supplies naturality under all simplicial operators. -/
@[ext] structure Family (K : SimplexCategoryᵒᵖ ⥤ Type v) where
  hom (x y : C) : Functor.HomObj (x ⟶[SSet] y) (φ x ⟶[SSet] φ y) K
  unit (x : C) (d) (k : K.obj d) :
    (hom x x).app d k ((eId SSet x).app d PUnit.unit) = (eId SSet (φ x)).app d PUnit.unit
  comp (x y z : C) (d) (k : K.obj d) (a : (x ⟶[SSet] y).obj d) (b : (y ⟶[SSet] z).obj d) :
    (hom x z).app d k ((eComp SSet x y z).app d (a, b)) =
      (eComp SSet (φ x) (φ y) (φ z)).app d ((hom x y).app d k a, (hom y z).app d k b)

variable {φ} in
/-- Restrict a family along a map of parameter spaces. -/
@[expose] def Family.restrict {K L : SimplexCategoryᵒᵖ ⥤ Type v} (a : Family φ L) (i : K ⟶ L) :
    Family φ K where
  hom x y := (a.hom x y).map i
  unit _ _ _ := a.unit ..
  comp _ _ _ _ _ _ _ := a.comp ..

/-- The simplicial set of enriched functors with this fixed action on objects. A simplex
is a family over the representable at that degree. -/
@[expose] def space : SSet.{u} where
  obj d := Family φ (coyoneda.obj (op d))
  map i := TypeCat.ofHom fun a ↦ a.restrict (coyoneda.map i.op)
  map_id _ := by ext; simp [Family.restrict]
  map_comp _ _ := by ext; rfl

/-- Evaluate a simplex of the mapping space on the indicated hom. -/
@[expose] def onHom (x y : C) : space φ ⟶ (ihom (x ⟶[SSet] y)).obj (φ x ⟶[SSet] φ y) where
  app _ := TypeCat.ofHom fun a ↦ a.hom x y
  naturality _ _ _ := rfl

/-- The Yoneda correspondence simultaneously on every hom. -/
@[expose] def familyEquiv (K : SSet.{u}) : (K ⟶ space φ) ≃ Family φ K where
  toFun f :=
    { hom x y := Functor.functorHomEquiv _ _ _ (f ≫ onHom φ x y)
      unit x n k := (f.app n k).unit x n (𝟙 n)
      comp x y z n k a b := (f.app n k).comp x y z n (𝟙 n) a b }
  invFun A :=
    { app n := TypeCat.ofHom fun k ↦
        { hom x y := ((Functor.functorHomEquiv _ _ K).symm (A.hom x y)).app n k
          unit x d q := A.unit x d (K.map q k)
          comp x y z d q a b := A.comp x y z d (K.map q k) a b }
      naturality n m f := by
        apply ConcreteCategory.hom_ext; intro k
        apply Family.ext; funext x y
        exact (((Functor.functorHomEquiv _ _ K).symm (A.hom x y)).naturality_apply f k) }
  left_inv f := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro k
    apply Family.ext; funext x y
    exact congrArg (fun m : K ⟶ (ihom (x ⟶[SSet] y)).obj (φ x ⟶[SSet] φ y) ↦ m.app n k)
      ((Functor.functorHomEquiv _ _ K).symm_apply_apply (f ≫ onHom φ x y))
  right_inv A := by
    apply Family.ext; funext x y
    exact (Functor.functorHomEquiv _ _ K).apply_symm_apply (A.hom x y)

/-- Evaluation of the actual presheaf internal hom at an operator and a parameter simplex. -/
abbrev atParam {K H : SSet.{u}} {n d : SimplexCategoryᵒᵖ}
    (f : ((ihom K).obj H).obj n) (q : n ⟶ d) (k : K.obj d) : H.obj d := f.app d q k

/-- The constant family of identities. -/
@[expose] def powerId (K : SSet.{u}) (x : D) : 𝟙_ SSet.{u} ⟶ (ihom K).obj (x ⟶[SSet] x) where
  app _ := TypeCat.ofHom fun _ ↦
    { app d _ := TypeCat.ofHom fun _ ↦ (eId SSet x).app d PUnit.unit
      naturality := fun {a b} f q ↦ by
        apply ConcreteCategory.hom_ext; intro k
        exact (eId SSet x).naturality_apply f PUnit.unit }
  naturality _ _ _ := rfl

/-- Pointwise enriched composition of two families with a common parameter. -/
@[expose] def powerComp (K : SSet.{u}) (x y z : D) :
    (ihom K).obj (x ⟶[SSet] y) ⊗ (ihom K).obj (y ⟶[SSet] z) ⟶ (ihom K).obj (x ⟶[SSet] z) where
  app n := TypeCat.ofHom fun ab ↦
    { app d q := TypeCat.ofHom fun k ↦ (eComp SSet x y z).app d (atParam ab.1 q k, atParam ab.2 q k)
      naturality := fun {a b} g q ↦ by
        apply ConcreteCategory.hom_ext; intro k
        have h₁ := ConcreteCategory.congr_hom (ab.1.naturality g q) k
        have h₂ := ConcreteCategory.congr_hom (ab.2.naturality g q) k
        change (eComp SSet x y z).app b (atParam ab.1 (q ≫ g) (K.map g k),
          atParam ab.2 (q ≫ g) (K.map g k)) = _
        change atParam ab.1 (q ≫ g) (K.map g k) = _ at h₁
        change atParam ab.2 (q ≫ g) (K.map g k) = _ at h₂
        rw [h₁, h₂]
        let args : ((x ⟶[SSet] y) ⊗ (y ⟶[SSet] z)).obj a := (atParam ab.1 q k, atParam ab.2 q k)
        exact (eComp SSet x y z).naturality_apply g args }
  naturality _ _ _ := rfl

/-- Exponentiate each hom simplicial set, keeping the objects of `D`. Both arrows in a
composite are evaluated at a single parameter, via the diagonal of `K`. -/
@[expose] def power (K : SSet.{u}) (D : SCat.{u}) : SCat.{u} :=
  @EnrichedCat.of SSet.{u} _ _ D
    { Hom := fun x y ↦ (ihom K).obj (x ⟶[SSet] y)
      id := powerId K
      comp := powerComp K
      id_comp := by
        intro x y; apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a
        apply Functor.functorHom_ext; intro d q; apply ConcreteCategory.hom_ext; intro k
        exact ConcreteCategory.congr_hom (congr_app (e_id_comp SSet x y) d) (atParam a q k)
      comp_id := by
        intro x y; apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a
        apply Functor.functorHom_ext; intro d q; apply ConcreteCategory.hom_ext; intro k
        exact ConcreteCategory.congr_hom (congr_app (e_comp_id SSet x y) d) (atParam a q k)
      assoc := by
        intro x y z t; apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a
        apply Functor.functorHom_ext; intro d q; apply ConcreteCategory.hom_ext; intro k
        let args : ((x ⟶[SSet] y) ⊗ ((y ⟶[SSet] z) ⊗ (z ⟶[SSet] t))).obj d :=
          (atParam a.1 q k, atParam a.2.1 q k, atParam a.2.2 q k)
        exact ConcreteCategory.congr_hom (congr_app (e_assoc SSet x y z t) d) args }

/-- Strict enriched functors with the specified (not merely isomorphic) object function. -/
abbrev Fixed (φ : C → D) (K : SSet.{u}) :=
  { F : EnrichedFunctor SSet.{u} C (power K D) // F.obj = φ }

private def swap {X Y K : SSet.{u}} (A : Functor.HomObj X Y K) : Functor.HomObj K Y X where
  app n a := TypeCat.ofHom fun k ↦ A.app n k a
  naturality {n m} f a := by
    apply ConcreteCategory.hom_ext; intro k
    exact ConcreteCategory.congr_hom (A.naturality f k) a

private def curryAction (X Y K : SSet.{u}) : Functor.HomObj X Y K ≃ (X ⟶ (ihom K).obj Y) :=
  (show Functor.HomObj X Y K ≃ Functor.HomObj K Y X from
    ⟨swap, swap, fun _ ↦ rfl, fun _ ↦ rfl⟩).trans (Functor.functorHomEquiv _ _ _).symm

private def toFixed {K : SSet.{u}} (A : Family φ K) : Fixed φ K :=
  ⟨{ obj := φ
     map x y := curryAction _ _ _ (A.hom x y)
     map_id x := by
       apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨⟩
       apply Functor.functorHom_ext; intro d q; apply ConcreteCategory.hom_ext; intro k
       exact (congrArg ((A.hom x x).app d k) ((eId SSet x).naturality_apply q PUnit.unit).symm).trans
         (A.unit x d k)
     map_comp x y z := by
       apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
       apply Functor.functorHom_ext; intro d q; apply ConcreteCategory.hom_ext; intro k
       let args : ((x ⟶[SSet] y) ⊗ (y ⟶[SSet] z)).obj n := (a, b)
       exact (congrArg ((A.hom x z).app d k) ((eComp SSet x y z).naturality_apply q args).symm).trans
         (A.comp x y z d k _ _) }, rfl⟩

private def ofFixed {K : SSet.{u}} (F : Fixed φ K) : Family φ K := by
  obtain ⟨⟨ψ, m, hi, hc⟩, rfl⟩ := F
  refine { hom := fun x y ↦ (curryAction _ _ _).symm (m x y), unit := ?_, comp := ?_ }
  · intro x d k
    exact congrArg (fun f : 𝟙_ SSet.{u} ⟶ (ihom K).obj ((show D from ψ x) ⟶[SSet] (show D from ψ x)) ↦
      atParam (f.app d PUnit.unit) (𝟙 d) k) (hi x)
  · intro x y z d k a b
    exact congrArg (fun f : (x ⟶[SSet] y) ⊗ (y ⟶[SSet] z) ⟶
        (ihom K).obj ((show D from ψ x) ⟶[SSet] (show D from ψ z)) ↦
      atParam (f.app d (a, b)) (𝟙 d) k) (hc x y z)

private def fixedEquiv (K : SSet.{u}) : Family φ K ≃ Fixed φ K where
  toFun := toFixed φ
  invFun := ofFixed φ
  left_inv A := by
    apply Family.ext; funext x y
    exact (curryAction _ _ _).symm_apply_apply (A.hom x y)
  right_inv F := by
    obtain ⟨⟨ψ, m, hi, hc⟩, rfl⟩ := F
    apply Subtype.ext
    refine EnrichedFunctor.ext SSet.{u} ?_ ?_
    · intro; rfl
    intro x y
    exact (Category.comp_id _).trans ((curryAction _ _ _).apply_symm_apply (m x y))

/-- Maps from an arbitrary simplicial parameter classify enriched functors to the powered
target with exactly the prescribed object function. -/
def represent (K : SSet.{u}) : (K ⟶ space φ) ≃ Fixed φ K := (familyEquiv φ K).trans (fixedEquiv φ K)

/-- The classified functor uses the original family on each hom. Uncurrying exchanges
only the parameter and the input arrow; the object equalities identify the output hom. -/
theorem represent_onHom {K : SSet.{u}} (f : K ⟶ space φ) (x y : C) :
    let F := represent φ K f
    MonoidalClosed.uncurry
      (homMap (B := power K D) F.val (congrFun F.property x) (congrFun F.property y)) =
      (β_ K (x ⟶[SSet] y)).hom ≫ MonoidalClosed.uncurry (f ≫ onHom φ x y) := by
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨k, a⟩
  change ((f.app n k).hom x y).app n (𝟙 _) ((x ⟶[SSet] y).map (𝟙 n) a) = _
  exact congrArg (((f.app n k).hom x y).app n (𝟙 n))
    (ConcreteCategory.congr_hom ((x ⟶[SSet] y).map_id n) a)

private def pull {K L : SSet.{u}} (i : K ⟶ L) (H : SSet.{u}) : (ihom L).obj H ⟶ (ihom K).obj H where
  app n := TypeCat.ofHom fun a ↦
    { app d q := i.app d ≫ a.app d q
      naturality {d e} f q := by
        rw [← Category.assoc, i.naturality, Category.assoc, a.naturality, Category.assoc] }
  naturality _ _ _ := rfl

private theorem pull_eq_pre {K L : SSet.{u}} (i : K ⟶ L) (H : SSet.{u}) :
    pull i H = (MonoidalClosed.pre i).app H := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre]
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨k, a⟩; rfl

/-- Restriction of an enriched power acts identically on objects and on each hom by
precomposition in the parameter. -/
@[expose] def restrictPower {K L : SSet.{u}} (i : K ⟶ L) (D : SCat.{u}) :
    EnrichedFunctor SSet.{u} (power L D) (power K D) where
  obj x := x
  map x y := (MonoidalClosed.pre i).app ((show D from x) ⟶[SSet] (show D from y))
  map_id x := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨⟩
    apply Functor.functorHom_ext; intro d q; apply ConcreteCategory.hom_ext; intro k; rfl
  map_comp x y z := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
    apply Functor.functorHom_ext; intro d q; apply ConcreteCategory.hom_ext; intro k; rfl

/-- On each powered hom this is ordinary internal-hom precomposition. -/
theorem restrictPower_map {K L : SSet.{u}} (i : K ⟶ L) (x y : D) :
    (restrictPower i D).map x y = (MonoidalClosed.pre i).app (x ⟶[SSet] y) := rfl

/-- Restriction of a classified family is postcomposition by the actual power map. -/
theorem represent_natural {K L : SSet.{u}} (i : K ⟶ L) (f : L ⟶ space φ) :
    (represent φ K (i ≫ f)).val = (represent φ L f).val.comp SSet (restrictPower i D) := by
  refine EnrichedFunctor.ext SSet ?_ ?_
  · intro; rfl
  intro x y
  refine (Category.comp_id _).trans ?_
  change _ = _ ≫ (MonoidalClosed.pre i).app (φ x ⟶[SSet] φ y)
  erw [← pull_eq_pre]
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a
  apply Functor.functorHom_ext; intro d q; apply ConcreteCategory.hom_ext; intro k; rfl

private def preFamily {B : SCat.{u}} (F : EnrichedFunctor SSet B C)
    {K : SimplexCategoryᵒᵖ ⥤ Type v} (a : Family φ K) : Family (C := B) (D := D) (φ ∘ F.obj) K where
  hom x y :=
    { app n k := (F.map x y).app n ≫ (a.hom (F.obj x) (F.obj y)).app n k
      naturality {n m} t k := by
        rw [← Category.assoc, (F.map x y).naturality t, Category.assoc,
          (a.hom (F.obj x) (F.obj y)).naturality, Category.assoc]
        rfl }
  unit x n k := (congrArg ((a.hom _ _).app n k)
    (ConcreteCategory.congr_hom (congr_app (F.map_id x) n) PUnit.unit)).trans (a.unit ..)
  comp x y z n k b c := by
    let args : ((x ⟶[SSet] y) ⊗ (y ⟶[SSet] z)).obj n := (b, c)
    exact (congrArg ((a.hom _ _).app n k)
      (ConcreteCategory.congr_hom (congr_app (F.map_comp x y z) n) args)).trans (a.comp ..)

/-- Restrict the source of a family; the new object function is literally `φ ∘ F.obj`. -/
def pre {B : SCat.{u}} (F : EnrichedFunctor SSet B C) :
    space φ ⟶ space (C := B) (D := D) (φ ∘ F.obj) where
  app _ := TypeCat.ofHom fun a ↦ preFamily φ F a
  naturality _ _ _ := rfl

private def postFamily {E : SCat.{u}} (F : EnrichedFunctor SSet D E)
    {K : SimplexCategoryᵒᵖ ⥤ Type v} (a : Family φ K) : Family (C := C) (D := E) (F.obj ∘ φ) K where
  hom x y :=
    { app n k := (a.hom x y).app n k ≫ (F.map (φ x) (φ y)).app n
      naturality {n m} t k := by
        rw [← Category.assoc, (a.hom x y).naturality, Category.assoc,
          (F.map (φ x) (φ y)).naturality, Category.assoc]
        rfl }
  unit x n k := (congrArg ((F.map (φ x) (φ x)).app n) (a.unit x n k)).trans
    (ConcreteCategory.congr_hom (congr_app (F.map_id (φ x)) n) PUnit.unit)
  comp x y z n k b c := by
    let args : ((φ x ⟶[SSet] φ y) ⊗ (φ y ⟶[SSet] φ z)).obj n :=
      ((a.hom x y).app n k b, (a.hom y z).app n k c)
    exact (congrArg ((F.map (φ x) (φ z)).app n) (a.comp x y z n k b c)).trans
      (ConcreteCategory.congr_hom (congr_app (F.map_comp (φ x) (φ y) (φ z)) n) args)

/-- Postcompose the functors in a family. -/
def post {E : SCat.{u}} (F : EnrichedFunctor SSet D E) :
    space φ ⟶ space (C := C) (D := E) (F.obj ∘ φ) where
  app _ := TypeCat.ofHom fun a ↦ postFamily φ F a
  naturality _ _ _ := rfl

/-- The restriction on the source hom is internal-hom precomposition. -/
theorem pre_onHom {B : SCat.{u}} (F : EnrichedFunctor SSet B C) (x y : B) :
    pre φ F ≫ onHom (C := B) (D := D) _ x y =
      onHom φ (F.obj x) (F.obj y) ≫ (MonoidalClosed.pre (F.map x y)).app _ :=
  congrArg (onHom φ (F.obj x) (F.obj y) ≫ ·) (pull_eq_pre _ _)

/-- The comparison on the target hom is internal-hom postcomposition. -/
theorem post_onHom {E : SCat.{u}} (F : EnrichedFunctor SSet D E) (x y : C) :
    post φ F ≫ onHom (C := C) (D := E) _ x y =
      onHom φ x y ≫ (ihom (x ⟶[SSet] y)).map (F.map (φ x) (φ y)) := by rfl

section Arrow
attribute [local instance] enrichedFunctorCategory
open SimplicialWalkingArrow

variable {S : SSet.{u}} (labels : SimplicialWalkingArrow S → D)

private def marks (K : SSet.{u}) : Fixed (C := asSCat S) (D := D) labels K ≃
    MarkedEnrichedFunctor (A := asSCat S) (C := power K D) .source .target
      (labels .source) (labels .target) where
  toFun F := ⟨F.val, congrFun F.property .source, congrFun F.property .target⟩
  invFun F := ⟨F.val, funext (fun s ↦ by cases s <;> first | exact F.property.1 | exact F.property.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def forwardEquiv (K : SSet.{u}) :
    (K ⟶ space (C := asSCat S) (D := D) labels) ≃
      (K ⟶ (ihom S).obj (labels .source ⟶[SSet] labels .target)) :=
  (represent (C := asSCat S) (D := D) labels K).trans <| (marks labels K).trans <|
    (markedFunctorEquiv S (C := power K D) (labels .source) (labels .target)).trans <|
      (curryAction S (labels .source ⟶[SSet] labels .target) K).symm.trans
        (Functor.functorHomEquiv _ _ _).symm

private theorem forwardEquiv_apply {K : SSet.{u}} (f : K ⟶ space (C := asSCat S) (D := D) labels) :
    forwardEquiv labels K f = f ≫ onHom (C := asSCat S) (D := D) labels .source .target := by
  let A := familyEquiv (C := asSCat S) (D := D) labels K f
  have eq : markedFunctorEquiv S (C := power K D) (labels .source) (labels .target)
      (marks labels K (represent (C := asSCat S) (D := D) labels K f)) =
        curryAction S _ K (A.hom .source .target) := by
    erw [markedFunctorEquiv_apply]
  change (Functor.functorHomEquiv S _ K).symm ((curryAction S _ K).symm (_)) = _
  erw [eq, Equiv.symm_apply_apply]
  exact (Functor.functorHomEquiv S _ K).symm_apply_apply _

/-- For a walking arrow the forward-hom evaluation is an isomorphism of simplicial sets,
even when both labels denote the same object. -/
noncomputable def walkingArrowIso :
    space (C := asSCat S) (D := D) labels ≅ (ihom S).obj (labels .source ⟶[SSet] labels .target) := by
  let f := onHom (C := asSCat S) (D := D) labels .source .target
  have hf : IsIso f := isIso_of_yoneda_map_bijective f fun K ↦ by
    have e : (fun g ↦ g ≫ f) = (forwardEquiv labels K) :=
      funext (fun g ↦ (forwardEquiv_apply labels g).symm)
    rw [e]; exact (forwardEquiv labels K).bijective
  exact @asIso _ _ _ _ f hf

/-- The isomorphism is the forward-hom evaluator, not an arbitrary isomorphism of spaces. -/
theorem walkingArrowIso_hom : (walkingArrowIso labels).hom =
    onHom (C := asSCat S) (D := D) labels .source .target := by rfl

/-- The generator identification carries source restriction to precomposition by the
original simplicial map. -/
theorem walkingArrowIso_pre {T : SSet.{u}} (i : T ⟶ S) :
    pre labels (walkingSimplicialArrow.map i) ≫
        (walkingArrowIso (D := D) (labels ∘ (walkingSimplicialArrow.map i).obj)).hom =
      (walkingArrowIso labels).hom ≫ (MonoidalClosed.pre i).app _ :=
  pre_onHom (C := asSCat S) (D := D) labels (walkingSimplicialArrow.map i) .source .target

/-- Postcomposition of the target functor acts on the same original forward hom. -/
theorem walkingArrowIso_post {E : SCat.{u}} (F : EnrichedFunctor SSet D E) :
    post (C := asSCat S) labels F ≫ (walkingArrowIso (D := E) (F.obj ∘ labels)).hom =
      (walkingArrowIso labels).hom ≫ (ihom S).map (F.map (labels .source) (labels .target)) :=
  post_onHom (C := asSCat S) (D := D) labels F .source .target

end Arrow

end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
