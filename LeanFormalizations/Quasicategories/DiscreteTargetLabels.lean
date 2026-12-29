module

public import LeanFormalizations.Quasicategories.ComponentSubcomplex
public import LeanFormalizations.Quasicategories.SimplicialComponentCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Discrete targets and component labels

[Cisinski, *Higher Categories and Homotopical Algebra*, §3.1.30](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=104)
(printed p. 88):
the component functor is left adjoint to the inclusion of sets as constant simplicial
sets. Its value is the colimit of the entire simplicial diagram, not only a quotient
of the vertices. We use Mathlib's `SSet.π₀Functor` throughout.

For a set `T`, the actual exponential `(ihom X).obj (disc T)` is constant at
`π₀ X → T`. Restricting a family therefore detects equality whenever the parameter
map meets every component. In particular a strict fibre over a named map inherits the
specified ambient horn filler. This is the discrete-label calculation needed in comparing
fixed-object-function mapping spaces before HTT A.3.2.26; no identification of a specific
enriched functor space with this fibre is asserted.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory MonoidalClosed HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.DiscreteTargetLabels

open SSet SimplicialComponents

/-- The constant simplicial set of labels. -/
abbrev disc (T : Type u) : SSet.{u} := (SimplicialObject.const (Type u)).obj T

variable {X X' K : SSet.{u}} {T U : Type u}

private abbrev first (d : SimplexCategoryᵒᵖ) := ⦋0⦌.const d.unop 0

/-- The component of a simplex, computed at its first vertex. -/
@[expose] def simplexClass {d : SimplexCategoryᵒᵖ} (x : X.obj d) : π₀ X :=
  π₀.mk (X.map (⦋0⦌.const d.unop 0).op x)

/-- Every choice of vertex yields the same component. -/
theorem simplexClass_eq {d : SimplexCategoryᵒᵖ} (x : X.obj d) (v : ⦋0⦌ ⟶ d.unop) :
    simplexClass x = π₀.mk (X.map v.op x) := by
  -- Test membership in the single component selected by `v`.
  let P := fun c ↦ c = π₀.mk (X.map v.op x)
  exact (mem_componentSubcomplex_iff P x (first d)).1 ((mem_componentSubcomplex_iff P x v).2 rfl)

@[simp] theorem simplexClass_vertex (x : X _⦋0⦌) : simplexClass x = π₀.mk x := by
  simpa only [op_id, Functor.map_id_apply] using simplexClass_eq x (𝟙 ⦋0⦌)

@[simp] theorem simplexClass_map {d e : SimplexCategoryᵒᵖ} (q : d ⟶ e) (x : X.obj d) :
    simplexClass (X.map q x) = simplexClass x := by
  change π₀.mk (X.map (first e).op (X.map q x)) = _
  rw [← Functor.map_comp_apply]
  exact (simplexClass_eq x (first e ≫ q.unop)).symm

/-- Label every simplex by its component. -/
@[expose] def projection (X : SSet.{u}) : X ⟶ disc (π₀ X) where
  app _ := TypeCat.ofHom simplexClass
  naturality _ _ q := ConcreteCategory.hom_ext _ _ (simplexClass_map q)

private theorem vertex_eval (f : X ⟶ disc T) {d : SimplexCategoryᵒᵖ}
    (v : ⦋0⦌ ⟶ d.unop) (x : X.obj d) : f.app _ (X.map v.op x) = f.app d x :=
  f.naturality_apply v.op x

/-- The ordinary universal property, using functions on the original quotient of vertices. -/
@[expose] def labelEquiv (X : SSet.{u}) (T : Type u) : (π₀ X → T) ≃ (X ⟶ disc T) where
  toFun k := projection X ≫ (SimplicialObject.const (Type u)).map (TypeCat.ofHom k)
  invFun f := π₀.lift (fun x ↦ f.app (op ⦋0⦌) x) (fun x y e ↦ by
    exact (congrArg (f.app (op ⦋0⦌)) e.src_eq.symm).trans
      ((vertex_eval f (SimplexCategory.δ 1) e.edge).trans
        ((vertex_eval f (SimplexCategory.δ 0) e.edge).symm.trans (congrArg (f.app (op ⦋0⦌)) e.tgt_eq))))
  left_inv k := by
    funext c; obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    exact congrArg k (simplexClass_vertex x)
  right_inv f := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    exact vertex_eval f (first d) x

@[simp] theorem labelEquiv_apply_app (k : π₀ X → T) {d : SimplexCategoryᵒᵖ} (x : X.obj d) :
    (labelEquiv X T k).app d x = k (simplexClass x) := rfl

@[simp] theorem labelEquiv_symm_mk (f : X ⟶ disc T) (v : X _⦋0⦌) :
    (labelEquiv X T).symm f (π₀.mk v) = f.app _ v := rfl

/-- The left adjoint is the existing simplicial component functor, acting by `mapπ₀`. -/
def componentAdjunction : π₀Functor.{u} ⊣ SimplicialObject.const (Type u) :=
  Adjunction.mkOfHomEquiv {
    homEquiv := fun X T ↦ TypeCat.homEquiv.trans (labelEquiv X T)
    homEquiv_naturality_left_symm := fun a b ↦ by
      apply ConcreteCategory.hom_ext; intro c; obtain ⟨v, rfl⟩ := π₀.mk_surjective c; rfl
    homEquiv_naturality_right := fun a b ↦ rfl }

/-- The unit is the map labelling the original simplices, with no replacement. -/
theorem componentAdjunction_unit (X : SSet.{u}) :
    componentAdjunction.unit.app X = projection X := by rfl

/-- The cocone on all simplices with values in their components. -/
@[expose] def componentsCocone (X : SSet.{u}) : Cocone X := ⟨π₀ X, projection X⟩

/-- Any cocone on the full underlying diagram descends uniquely to `π₀ X`. -/
def componentsIsColimit (X : SSet.{u}) : IsColimit (componentsCocone X) where
  desc s := TypeCat.ofHom ((labelEquiv X s.pt).symm s.ι)
  fac s d := congr_app ((labelEquiv X s.pt).apply_symm_apply s.ι) d
  uniq s m hm := by
    apply ConcreteCategory.hom_ext; intro c; obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    have e := ConcreteCategory.congr_hom (hm (op ⦋0⦌)) x
    change m (simplexClass x) = s.ι.app _ x at e
    rw [simplexClass_vertex] at e
    exact e

/-- Maps into a discrete target agree if they agree on vertices. -/
theorem discrete_ext {f g : X ⟶ disc T} (h : ∀ x : X _⦋0⦌, f.app _ x = g.app _ x) : f = g := by
  apply (labelEquiv X T).symm.injective
  funext c; obtain ⟨x, rfl⟩ := π₀.mk_surjective c; exact h x

/-- The component label is natural in the simplicial set, on the original simplices. -/
theorem simplexClass_natural (i : X' ⟶ X) {d : SimplexCategoryᵒᵖ} (x : X'.obj d) :
    simplexClass (i.app d x) = mapπ₀ i (simplexClass x) :=
  congrArg π₀.mk (i.naturality_apply (first d).op x).symm

/-- Evaluate a table of labels on the component of a simplex. -/
@[expose] def evaluate (X : SSet.{u}) (T : Type u) : X ⊗ disc (π₀ X → T) ⟶ disc T where
  app _ := TypeCat.ofHom fun p ↦ p.2 (simplexClass p.1)
  naturality n m i := by
    apply ConcreteCategory.hom_ext; rintro ⟨x, f⟩; exact congrArg f (simplexClass_map i x)

private def tables (X K : SSet.{u}) (T : Type u) :
    (π₀ K → π₀ X → T) ≃ (π₀ (X ⊗ K) → T) where
  toFun t c := t ((π₀ProdEquiv X K c).2) ((π₀ProdEquiv X K c).1)
  invFun f k x := f ((π₀ProdEquiv X K).symm (x, k))
  left_inv t := by funext k x; simp
  right_inv f := by funext c; simp

private def curryTables (X K : SSet.{u}) (T : Type u) :
    (K ⟶ disc (π₀ X → T)) ≃ (K ⟶ (ihom X).obj (disc T)) :=
  (labelEquiv K _).symm.trans <| (tables X K T).trans <|
    (labelEquiv (X ⊗ K) T).trans ((ihom.adjunction X).homEquiv K (disc T))

private theorem curryTables_apply (b : K ⟶ disc (π₀ X → T)) :
    curryTables X K T b = b ≫ curry (evaluate X T) := by
  apply uncurry_injective
  change uncurry (curry (labelEquiv _ _ _)) = _
  rw [uncurry_curry, uncurry_natural_left, uncurry_curry]
  apply discrete_ext
  rintro ⟨x, k⟩
  let a := tables X K T ((labelEquiv K _).symm b)
  have e := congrArg (fun z : π₀ X × π₀ K ↦ (labelEquiv K _).symm b z.2 z.1)
    (π₀ProdEquiv_mk X K (x, k))
  exact (congrArg a (simplexClass_vertex (X := X ⊗ K) (x, k))).trans
    (e.trans (congrArg (b.app _ k) (simplexClass_vertex x).symm))

/-- The actual simplicial function space into a discrete target is discrete, with one
point for every labelling of the components. Neither source nor target must be inhabited. -/
noncomputable def internalHomIso (X : SSet.{u}) (T : Type u) :
    disc (π₀ X → T) ≅ (ihom X).obj (disc T) := by
  let f := curry (evaluate X T)
  have hf : IsIso f := isIso_of_yoneda_map_bijective f fun K ↦ by
    have e : (fun b ↦ b ≫ f) = curryTables X K T := funext (fun b ↦ (curryTables_apply b).symm)
    rw [e]; exact (curryTables X K T).bijective
  exact @asIso _ _ _ _ f hf

@[simp] theorem internalHomIso_hom (X : SSet.{u}) (T : Type u) :
    (internalHomIso X T).hom = curry (evaluate X T) := by rfl

/-- Evaluation of a varying family. The input arrow and the parameter retain their
own component labels and the result is the original entry of the table. -/
theorem uncurry_family (b : K ⟶ disc (π₀ X → T)) {d : SimplexCategoryᵒᵖ} (x : X.obj d) (k : K.obj d) :
    (uncurry (b ≫ (internalHomIso X T).hom)).app d (x, k) = b.app d k (simplexClass x) := by
  rw [internalHomIso_hom, uncurry_natural_left, uncurry_curry]; rfl

/-- Change of the source restricts a table along the induced map of components. -/
theorem internalHomIso_pre (i : X' ⟶ X) (T : Type u) :
    (internalHomIso X T).hom ≫ (MonoidalClosed.pre i).app (disc T) =
      (SimplicialObject.const (Type u)).map (TypeCat.ofHom (fun f : π₀ X → T ↦ f ∘ mapπ₀ i)) ≫
        (internalHomIso X' T).hom := by
  apply uncurry_injective
  rw [internalHomIso_hom, internalHomIso_hom, uncurry_pre_app, uncurry_natural_left,
    uncurry_curry, uncurry_curry]
  apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨x, t⟩
  exact congrArg t (simplexClass_natural i x)

/-- Change of labels postcomposes the same table entrywise. -/
theorem internalHomIso_post (X : SSet.{u}) (j : T → U) :
    (internalHomIso X T).hom ≫ (ihom X).map ((SimplicialObject.const (Type u)).map (TypeCat.ofHom j)) =
      (SimplicialObject.const (Type u)).map (TypeCat.ofHom (fun f : π₀ X → T ↦ j ∘ f)) ≫
        (internalHomIso X U).hom := by
  apply uncurry_injective
  rw [internalHomIso_hom, internalHomIso_hom, uncurry_natural_right, uncurry_natural_left,
    uncurry_curry, uncurry_curry]
  rfl

/-- The point for a particular map is the constant table at its component function. -/
theorem point_eq (a : X ⟶ disc T) :
    (SSet.const (X := 𝟙_ SSet.{u}) (Y := disc (π₀ X → T)) ((labelEquiv X T).symm a)) ≫
        (internalHomIso X T).hom = curry' a := by
  apply uncurry_injective
  rw [internalHomIso_hom, uncurry_natural_left, uncurry_curry, curry', uncurry_curry]
  apply discrete_ext
  rintro ⟨x, _⟩
  change (labelEquiv X T).symm a (simplexClass x) = a.app _ x
  rw [simplexClass_vertex, labelEquiv_symm_mk]

/-- The inclusion of a named point in the discrete-target exponential is a Kan
fibration. No connectedness or fibrancy hypothesis on `X` is needed. -/
theorem point_fibration (a : X ⟶ disc T) : Fibration (curry' a) := by
  rw [← point_eq a]
  let f := SSet.const (X := 𝟙_ SSet.{u}) (Y := disc (π₀ X → T)) ((labelEquiv X T).symm a)
  let : Fibration f := SSet.fibration_of_const (A := PUnit) (B := π₀ X → T) f
  exact inferInstanceAs (Fibration (f ≫ (internalHomIso X T).hom))

variable {E : SSet.{u}} (q : E ⟶ (ihom X).obj (disc T)) (a : X ⟶ disc T)

/-- A family of discrete-target labels is determined on any parameter meeting every
component. Surjectivity on all vertices is not necessary. -/
theorem restrict_injective {P Q : SSet.{u}} (i : P ⟶ Q) (hi : Function.Surjective (mapπ₀ i)) :
    Function.Injective (fun f : Q ⟶ (ihom X).obj (disc T) ↦ i ≫ f) := by
  intro f g he
  apply (cancel_mono (internalHomIso X T).inv).1
  apply (labelEquiv Q (π₀ X → T)).symm.injective
  funext c
  obtain ⟨b, rfl⟩ := hi c
  obtain ⟨x, rfl⟩ := π₀.mk_surjective b
  exact congrArg (fun h : P ⟶ (ihom X).obj (disc T) ↦
    ((h ≫ (internalHomIso X T).inv).app (op ⦋0⦌)) x) he

/-- The strict fibre over the named map, before any replacement. -/
noncomputable abbrev labelFibre := pullback q (curry' a)

/-- The inclusion of a strict label fibre is a Kan fibration, even if the ambient
space is not Kan. -/
theorem fibre_fibration : Fibration (pullback.fst q (curry' a)) := by
  rw [modelCategoryQuillen.fibration_iff]
  exact modelCategoryQuillen.J.rlp.of_isPullback (IsPullback.of_hasPullback q (curry' a)).flip
    ((modelCategoryQuillen.fibration_iff _).1 (point_fibration a))

/-- Over a Kan ambient space the strict label fibre is Kan. -/
theorem fibre_kan [E.KanComplex] : (labelFibre q a).KanComplex := by
  let := fibre_fibration q a
  exact isFibrant_of_fibration (pullback.fst q (curry' a))

/-- If the test map meets every component then even a non-horn restriction determines
the prescribed lift uniquely. Neither `q` nor the ambient space has a fibrancy premise. -/
theorem lift_of_surjective_components {P Q : SSet.{u}} (i : P ⟶ Q)
    (hi : Function.Surjective (mapπ₀ i)) (h : P ⟶ labelFibre q a) (b : Q ⟶ E)
    (he : h ≫ pullback.fst q (curry' a) = i ≫ b) :
    ∃! l : Q ⟶ labelFibre q a, i ≫ l = h ∧ l ≫ pullback.fst q (curry' a) = b := by
  let t := CartesianMonoidalCategory.toUnit Q
  have w : b ≫ q = t ≫ curry' a := by
    apply restrict_injective i hi
    calc
      i ≫ b ≫ q = h ≫ pullback.fst q (curry' a) ≫ q := by rw [← Category.assoc, ← he, Category.assoc]
      _ = h ≫ pullback.snd q (curry' a) ≫ curry' a := by rw [pullback.condition]
      _ = i ≫ t ≫ curry' a := by
        simpa only [Category.assoc] using congrArg (· ≫ curry' a)
          (CartesianMonoidalCategory.toUnit_unique (h ≫ pullback.snd q (curry' a)) (i ≫ t))
  refine ⟨pullback.lift b t w, ⟨?_, pullback.lift_fst ..⟩, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, he]
    · exact CartesianMonoidalCategory.toUnit_unique _ _
  · intro l hl
    apply pullback.hom_ext
    · exact hl.2.trans (pullback.lift_fst ..).symm
    · exact CartesianMonoidalCategory.toUnit_unique _ _

/-- Both triangles of the lift, for the given simplex of `E` (not a substituted filler). -/
theorem lift_horn {n : ℕ} (k : Fin (n + 2)) (h : (Λ[n + 1, k] : SSet.{u}) ⟶ labelFibre q a)
    (b : (Δ[n + 1] : SSet.{u}) ⟶ E) (he : h ≫ pullback.fst q (curry' a) = Λ[n + 1, k].ι ≫ b) :
    ∃ l : Δ[n + 1] ⟶ labelFibre q a, Λ[n + 1, k].ι ≫ l = h ∧ l ≫ pullback.fst q (curry' a) = b := by
  let sq : CommSq h Λ[n + 1, k].ι (pullback.fst q (curry' a)) b := ⟨he⟩
  let := fibre_fibration q a
  obtain ⟨l⟩ := (inferInstance : sq.HasLift).exists_lift
  exact ⟨l.l, l.fac_left, l.fac_right⟩

end LeanFormalizations.Quasicategories.DiscreteTargetLabels
