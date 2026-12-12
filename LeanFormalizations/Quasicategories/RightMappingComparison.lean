module

public import LeanFormalizations.Quasicategories.RightMappingWeight
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Enriched.EnrichedCat
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

/-!
# From right mapping spaces to realized enriched Homs

For a realization R with objects naturally identified with vertices, define
the cosimplicial weight Q by taking the simplicial Hom in R(J) between the
two marked points of the collapsed cone. The comparison out of Q-realization
acts on each simplex by applying R to its marked map from J.

This constructs the map in [HTT §2.2.4](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L816-L833)
with the weights of [HTT §2.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L258-L266)
when R is coherent realization. The weak equivalence assertion for
quasicategories is separate.
-/

@[expose] public section

open CategoryTheory Limits EnrichedCategory Opposite
open scoped Simplicial
universe u

namespace LeanFormalizations.Quasicategories
noncomputable section

namespace RightMappingComparison

/-- Small simplicial categories, with both objects and hom simplices in universe u. -/
abbrev SCat := EnrichedCat.{u, u + 1, u} SSet.{u}

/-- The underlying category of Mathlib's bicategory of simplicial categories.
Use the same enriched functors and their strict composition locally, without
installing a global instance. -/
@[instance_reducible] def enrichedFunctorCategory : Category.{u} SCat.{u} where
  toCategoryStruct := EnrichedCat.bicategory.toCategoryStruct
  id_comp F := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    exact (Category.comp_id (𝟙 _ ≫ F.map x y)).trans (Category.id_comp _)
  comp_id F := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    exact (Category.comp_id (F.map x y ≫ 𝟙 _)).trans (Category.comp_id _)
  assoc F G H := by
    refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    exact (Category.comp_id ((F.map x y ≫ G.map _ _) ≫ H.map _ _)).trans
      (Category.assoc _ _ _)

attribute [local instance] enrichedFunctorCategory

/-- The object type and object function of a simplicial category and enriched functor. -/
def objects : SCat.{u} ⥤ Type u where
  obj C := C
  map F := ↾F.obj
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The vertex-set functor. -/
abbrev vertices : SSet.{u} ⥤ Type u :=
  (evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌)

variable {A B C : SCat.{u}}

/-- Evaluate an enriched functor on a Hom with specified images of the endpoints. -/
def homMap (F : EnrichedFunctor SSet.{u} A B) {a b : A} {c d : B}
    (ha : F.obj a = c) (hb : F.obj b = d) :
    (a ⟶[SSet.{u}] b) ⟶ (c ⟶[SSet.{u}] d) :=
  F.map a b ≫ eqToHom (by rw [ha, hb])

private theorem homMap_id {F : EnrichedFunctor SSet.{u} A A}
    (e : F = EnrichedFunctor.id SSet.{u} A) {a b : A} (ha : F.obj a = a) (hb : F.obj b = b) :
    homMap F ha hb = 𝟙 _ := by
  subst F
  exact Category.comp_id _

/-- The transported maps on enriched Homs compose with both marked endpoints fixed. -/
theorem homMap_comp {F : EnrichedFunctor SSet.{u} A B} {G : EnrichedFunctor SSet.{u} B C}
    {H : EnrichedFunctor SSet.{u} A C} (e : F.comp SSet.{u} G = H)
    {a b : A} {c d : B} {s t : C}
    (ha : F.obj a = c) (hb : F.obj b = d) (hc : G.obj c = s) (hd : G.obj d = t)
    (hs : H.obj a = s) (ht : H.obj b = t) :
    homMap F ha hb ≫ homMap G hc hd = homMap H hs ht := by
  subst H
  cases ha
  cases hb
  cases hc
  cases hd
  simp only [homMap, EnrichedFunctor.comp_map, eqToHom_refl, Category.comp_id]
  exact (Category.comp_id _).symm

variable (R : SSet.{u} ⥤ SCat.{u}) (v : R ⋙ objects ≅ vertices)
variable {X Y Z : SSet.{u}}

/-- The object of the realization labelled by x. -/
abbrev vertex (x : X _⦋0⦌) : R.obj X := v.inv.app X x

/-- The actual enriched Hom between the realized vertices in their given order. -/
abbrev realizedHom (x y : X _⦋0⦌) : SSet.{u} :=
  vertex R v x ⟶[SSet.{u}] vertex R v y

theorem vertex_map (f : X ⟶ Y) (x : X _⦋0⦌) :
    (R.map f).obj (vertex R v x) = vertex R v (f.app (op ⦋0⦌) x) :=
  (v.inv.naturality_apply f x).symm

/-- Action of a marked simplicial map on the Hom of the realized endpoints. -/
def realizedHomMap (f : X ⟶ Y) {x y : X _⦋0⦌} {s t : Y _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = s) (hy : f.app (op ⦋0⦌) y = t) :
    realizedHom R v x y ⟶ realizedHom R v s t :=
  homMap (R.map f) ((vertex_map R v f x).trans (congrArg (vertex R v) hx))
    ((vertex_map R v f y).trans (congrArg (vertex R v) hy))

theorem realizedHomMap_id {f : X ⟶ X} (e : f = 𝟙 X) {x y : X _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = x) (hy : f.app (op ⦋0⦌) y = y) :
    realizedHomMap R v f hx hy = 𝟙 _ :=
  homMap_id ((congrArg R.map e).trans (R.map_id X)) _ _

theorem realizedHomMap_comp {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) {x y : X _⦋0⦌} {s t : Y _⦋0⦌} {a b : Z _⦋0⦌}
    (hx : f.app (op ⦋0⦌) x = s) (hy : f.app (op ⦋0⦌) y = t)
    (hs : g.app (op ⦋0⦌) s = a) (ht : g.app (op ⦋0⦌) t = b)
    (ha : h.app (op ⦋0⦌) x = a) (hb : h.app (op ⦋0⦌) y = b) :
    realizedHomMap R v f hx hy ≫ realizedHomMap R v g hs ht =
      realizedHomMap R v h ha hb :=
  homMap_comp ((R.map_comp f g).symm.trans (congrArg R.map e)) _ _ _ _ _ _

/-- The vertex of J represented by the collapsed first block. -/
abbrev source (d : SimplexCategory) : (rightMappingWeight.{u}.obj d) _⦋0⦌ :=
  SSet.yonedaEquiv (rightMappingWeightSource.app d)

/-- The vertex of J represented by the right-hand cone point. -/
abbrev target (d : SimplexCategory) : (rightMappingWeight.{u}.obj d) _⦋0⦌ :=
  SSet.yonedaEquiv (rightMappingWeightTarget.app d)

theorem map_source {c d : SimplexCategory} (k : c ⟶ d) :
    (rightMappingWeight.{u}.map k).app (op ⦋0⦌) (source c) = source d := by
  rw [source, ← SSet.yonedaEquiv_comp, rightMappingWeightSource_map]

theorem map_target {c d : SimplexCategory} (k : c ⟶ d) :
    (rightMappingWeight.{u}.map k).app (op ⦋0⦌) (target c) = target d := by
  rw [target, ← SSet.yonedaEquiv_comp, rightMappingWeightTarget_map]

end RightMappingComparison

open RightMappingComparison
attribute [local instance] enrichedFunctorCategory

variable (R : SSet.{u} ⥤ SCat.{u}) (v : R ⋙ objects ≅ vertices)
variable {X Y : SSet.{u}}

/-- The cosimplicial simplicial set Q of Homs in R(J) from the source to the target. -/
def rightMappingCoherentWeight : CosimplicialObject SSet.{u} where
  obj d := realizedHom R v (source d) (target d)
  map k := realizedHomMap R v (rightMappingWeight.map k) (map_source k) (map_target k)
  map_id d := realizedHomMap_id R v (rightMappingWeight.map_id d) _ _
  map_comp k l := (realizedHomMap_comp R v (rightMappingWeight.map_comp k l).symm
    (map_source k) (map_target k) (map_source l) (map_target l)
    (map_source (k ≫ l)) (map_target (k ≫ l))).symm

/-- Realization with the weights Q is the left Kan extension along simplicial Yoneda. -/
abbrev rightMappingRealization : SSet.{u} ⥤ SSet.{u} :=
  SSet.stdSimplex.{u}.leftKanExtension (rightMappingCoherentWeight R v)

/-- On representables the realization recovers Q, naturally in the ordinal. -/
def rightMappingRealizationStdSimplexIso :
    SSet.stdSimplex.{u} ⋙ rightMappingRealization R v ≅ rightMappingCoherentWeight R v := by
  let Q := rightMappingCoherentWeight R v
  letI : IsIso (SSet.stdSimplex.{u}.leftKanExtensionUnit Q) :=
    (SSet.stdSimplex.{u}.isPointwiseLeftKanExtensionLeftKanExtensionUnit Q).isIso_hom
  exact (asIso (SSet.stdSimplex.{u}.leftKanExtensionUnit Q)).symm

/-- A simplex presented as a map from the standard simplex gives the marked
map out of J that will be realized. -/
abbrev rightMappingMarkedMap {d : SimplexCategory} (x y : X _⦋0⦌)
    (a : SSet.stdSimplex.obj d ⟶ rightMappingSpace x y) :
    rightMappingWeight.obj d ⟶ X :=
  (rightMappingSpaceConeEquiv (SSet.stdSimplex.obj d) x y a).val

theorem rightMappingMarkedMap_source {d : SimplexCategory} (x y : X _⦋0⦌)
    (a : SSet.stdSimplex.obj d ⟶ rightMappingSpace x y) :
    (rightMappingMarkedMap x y a).app (op ⦋0⦌) (source d) = x := by
  have h : rightMappingWeightSource.app d ≫ rightMappingMarkedMap x y a = SSet.const x :=
    (rightMappingSpaceConeEquiv (SSet.stdSimplex.obj d) x y a).property.1
  rw [source, ← SSet.yonedaEquiv_comp, h, SSet.yonedaEquiv_const]

theorem rightMappingMarkedMap_target {d : SimplexCategory} (x y : X _⦋0⦌)
    (a : SSet.stdSimplex.obj d ⟶ rightMappingSpace x y) :
    (rightMappingMarkedMap x y a).app (op ⦋0⦌) (target d) = y := by
  have h : rightMappingWeightTarget.app d ≫ rightMappingMarkedMap x y a = SSet.const y :=
    (rightMappingSpaceConeEquiv (SSet.stdSimplex.obj d) x y a).property.2
  rw [target, ← SSet.yonedaEquiv_comp, h, SSet.yonedaEquiv_const]

/-- The comparison on the simplex a applies R to its marked map and then
takes the enriched map between the two specified Homs. -/
def rightMappingComparisonSimplex {d : SimplexCategory} (x y : X _⦋0⦌)
    (a : SSet.stdSimplex.obj d ⟶ rightMappingSpace x y) :
    (rightMappingCoherentWeight R v).obj d ⟶ realizedHom R v x y :=
  realizedHomMap R v (rightMappingMarkedMap x y a) (rightMappingMarkedMap_source x y a)
    (rightMappingMarkedMap_target x y a)

@[reassoc]
theorem rightMappingComparisonSimplex_restrict {c d : SimplexCategory} (x y : X _⦋0⦌)
    (k : c ⟶ d) (a : SSet.stdSimplex.obj d ⟶ rightMappingSpace x y) :
    (rightMappingCoherentWeight R v).map k ≫ rightMappingComparisonSimplex R v x y a =
      rightMappingComparisonSimplex R v x y (SSet.stdSimplex.map k ≫ a) := by
  have h : rightMappingWeight.map k ≫ rightMappingMarkedMap x y a =
      rightMappingMarkedMap x y (SSet.stdSimplex.map k ≫ a) :=
    (rightMappingSpaceConeEquiv_pre x y (SSet.stdSimplex.map k) a).symm
  exact realizedHomMap_comp R v h (map_source k) (map_target k)
    (rightMappingMarkedMap_source x y a) (rightMappingMarkedMap_target x y a)
    (rightMappingMarkedMap_source x y _) (rightMappingMarkedMap_target x y _)

@[reassoc]
theorem rightMappingComparisonSimplex_post {d : SimplexCategory} (f : X ⟶ Y) (x y : X _⦋0⦌)
    (a : SSet.stdSimplex.obj d ⟶ rightMappingSpace x y) :
    rightMappingComparisonSimplex R v x y a ≫
        realizedHomMap R v f (x := x) (y := y) rfl rfl =
      rightMappingComparisonSimplex R v (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
        (a ≫ rightMappingSpaceMap f x y) := by
  have h : rightMappingMarkedMap x y a ≫ f =
      rightMappingMarkedMap (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
        (a ≫ rightMappingSpaceMap f x y) :=
    (rightMappingSpaceConeEquiv_post f x y a).symm
  exact realizedHomMap_comp R v h (rightMappingMarkedMap_source x y a)
    (rightMappingMarkedMap_target x y a) rfl rfl
    (rightMappingMarkedMap_source _ _ _) (rightMappingMarkedMap_target _ _ _)

/-- The realized simplex maps form a cocone over all simplices of the right mapping space. -/
def rightMappingComparisonCocone (x y : X _⦋0⦌) :
    Cocone (CostructuredArrow.proj SSet.stdSimplex.{u} (rightMappingSpace x y) ⋙
      rightMappingCoherentWeight R v) where
  pt := realizedHom R v x y
  ι :=
    { app := fun a ↦ rightMappingComparisonSimplex R v x y a.hom
      naturality := by
        intro a b k
        change (rightMappingCoherentWeight R v).map k.left ≫
          rightMappingComparisonSimplex R v x y b.hom =
          rightMappingComparisonSimplex R v x y a.hom ≫ 𝟙 _
        rw [rightMappingComparisonSimplex_restrict, CostructuredArrow.w, Category.comp_id] }

/-- The canonical comparison from the Q-realization of the right mapping
space to the actual simplicial Hom between the realized vertices. -/
def rightMappingComparison (x y : X _⦋0⦌) :
    (rightMappingRealization R v).obj (rightMappingSpace x y) ⟶ realizedHom R v x y :=
  (SSet.stdSimplex.{u}.leftKanExtensionObjIsoColimit (rightMappingCoherentWeight R v)
    (rightMappingSpace x y)).hom ≫ colimit.desc _ (rightMappingComparisonCocone R v x y)

/-- The comparison acts on every generating simplex by the realized marked map. -/
@[reassoc]
theorem rightMappingComparison_ι {d : SimplexCategory} (x y : X _⦋0⦌)
    (a : SSet.stdSimplex.obj d ⟶ rightMappingSpace x y) :
    (SSet.stdSimplex.leftKanExtensionUnit (rightMappingCoherentWeight R v)).app d ≫
      (rightMappingRealization R v).map a ≫ rightMappingComparison R v x y =
    rightMappingComparisonSimplex R v x y a := by
  let A : CostructuredArrow SSet.stdSimplex (rightMappingSpace x y) := CostructuredArrow.mk a
  exact (SSet.stdSimplex.ι_leftKanExtensionObjIsoColimit_hom_assoc
    (rightMappingCoherentWeight R v) (rightMappingSpace x y) A
    (colimit.desc _ (rightMappingComparisonCocone R v x y))).trans
      (colimit.ι_desc (rightMappingComparisonCocone R v x y) A)

/-- With Q identified as the realization of standard simplices, the generator
indexed by a simplex acts by applying R to the marked map from J. -/
@[reassoc]
theorem rightMappingComparison_generator {d : SimplexCategory} (x y : X _⦋0⦌)
    (a : (rightMappingSpace x y).obj (op d)) :
    (rightMappingRealizationStdSimplexIso R v).inv.app d ≫
      (rightMappingRealization R v).map (SSet.yonedaEquiv.symm a) ≫
        rightMappingComparison R v x y =
    realizedHomMap R v (rightMappingSpaceSimplexEquiv d x y a).val
      (rightMappingMarkedMap_source x y (SSet.yonedaEquiv.symm a))
      (rightMappingMarkedMap_target x y (SSet.yonedaEquiv.symm a)) :=
  rightMappingComparison_ι R v x y (SSet.yonedaEquiv.symm a)

/-- Naturality of the comparison under postcomposition by every ambient map. -/
@[reassoc]
theorem rightMappingComparison_naturality (f : X ⟶ Y) (x y : X _⦋0⦌) :
    (rightMappingRealization R v).map (rightMappingSpaceMap f x y) ≫
      rightMappingComparison R v (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) =
    rightMappingComparison R v x y ≫ realizedHomMap R v f (x := x) (y := y) rfl rfl := by
  let Q := rightMappingCoherentWeight R v
  let Z := rightMappingSpace x y
  let e := SSet.stdSimplex.{u}.leftKanExtensionObjIsoColimit Q Z
  apply (cancel_epi e.inv).mp
  apply colimit.hom_ext
  intro a
  dsimp only [e, Q, Z]
  rw [CategoryTheory.Functor.ι_leftKanExtensionObjIsoColimit_inv_assoc,
    CategoryTheory.Functor.ι_leftKanExtensionObjIsoColimit_inv_assoc,
    ← CategoryTheory.Functor.map_comp_assoc, rightMappingComparison_ι,
    rightMappingComparison_ι_assoc, rightMappingComparisonSimplex_post]

end
end LeanFormalizations.Quasicategories
