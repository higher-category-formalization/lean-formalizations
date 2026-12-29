module

public import LeanFormalizations.Quasicategories.TwoPointShapes
public import LeanFormalizations.Quasicategories.RightMappingWeight

/-!
# Interval probes for the right mapping space

For the collapsed cone on `T`, its two marks are the collapsed base and the
cone point. At `T = Δ[n]` these are the intervals of [HHR §6.2](https://arxiv.org/pdf/2111.00069v2#page=37).
A simplex operator acts by the native map of weights. Both projections to the
ordinal category remember that very operator; no full-faithfulness assumption
on a realization functor is needed to compare these comma categories.
-/

@[expose] public section
open CategoryTheory Limits SSet Opposite
open scoped Simplicial
universe u
namespace LeanFormalizations.Quasicategories.TwoPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Both distinguished points of the native collapsed cone. -/
abbrev probe (T : SSet.{u}) := mark (rightMappingConeSource T) (rightMappingConeTarget T)

def probeMap {T U : SSet.{u}} (k : T ⟶ U) : probe T ⟶ probe U :=
  (homEquiv (probe T) (probe U)).symm ⟨rightMappingConeMap k,
    by simpa only [probe, src_mark] using rightMappingConeSource_map k,
    by simpa only [probe, tgt_mark] using rightMappingConeTarget_map k⟩

/-- The actual interval functor; its underlying cosimplicial object is `rightMappingWeight`. -/
abbrev intervals : SimplexCategory ⥤ Obj.{u} where
  obj d := probe (stdSimplex.obj d)
  map k := probeMap (stdSimplex.map k)
  map_id d := Under.UnderMorphism.ext (rightMappingWeight.map_id d)
  map_comp k l := Under.UnderMorphism.ext (rightMappingWeight.map_comp k l)

theorem intervals_map_right {a b : SimplexCategory} (k : a ⟶ b) :
    (intervals.{u}.map k).right = rightMappingWeight.map k := rfl

/-- Ambient postcomposition when the ordered pair of vertices moves with the map. -/
def ambient {X Y : SSet.{u}} (h : X ⟶ Y) (x y : X _⦋0⦌) :
    vertices x y ⟶ vertices (h.app _ x) (h.app _ y) :=
  (homEquiv _ _).symm ⟨h, by simp [vertices], by simp [vertices]⟩

/-- Encode a map to the right mapping space by its actual pointed map on the collapsed cone. -/
def probeEquiv {X : SSet.{u}} (T : SSet.{u}) (x y : X _⦋0⦌) :
    (T ⟶ rightMappingSpace x y) ≃ (probe T ⟶ vertices x y) :=
  (rightMappingSpaceConeEquiv T x y).trans <|
    (Equiv.subtypeEquivRight (fun f : rightMappingCone T ⟶ X ↦ by
      change (_ = _ ∧ _ = _) ↔ (src (probe T) ≫ f = src (vertices x y) ∧ tgt (probe T) ≫ f = tgt (vertices x y))
      simp only [probe, vertices, src_mark, tgt_mark])).trans
      (homEquiv (probe T) (vertices x y)).symm

theorem probeEquiv_right {X : SSet.{u}} (T : SSet.{u}) (x y : X _⦋0⦌) (a : T ⟶ rightMappingSpace x y) :
    (probeEquiv T x y a).right = (rightMappingSpaceConeEquiv T x y a).val := rfl

theorem probeEquiv_pre {T U X : SSet.{u}} (k : T ⟶ U) (x y : X _⦋0⦌) (a : U ⟶ rightMappingSpace x y) :
    probeEquiv T x y (k ≫ a) = probeMap k ≫ probeEquiv U x y a :=
  Under.UnderMorphism.ext (rightMappingSpaceConeEquiv_pre x y k a)

theorem probeEquiv_post {T X Y : SSet.{u}} (h : X ⟶ Y) (x y : X _⦋0⦌) (a : T ⟶ rightMappingSpace x y) :
    probeEquiv T (h.app _ x) (h.app _ y) (a ≫ rightMappingSpaceMap h x y) = probeEquiv T x y a ≫ ambient h x y :=
  Under.UnderMorphism.ext (rightMappingSpaceConeEquiv_post h x y a)

variable {X : SSet.{u}} (x y : X _⦋0⦌)
/-- Simplices and operators of the right mapping space. -/
abbrev Simplices := CostructuredArrow stdSimplex (rightMappingSpace x y)
/-- Intervals over the given endpoints, with operators from the ordinal category. -/
abbrev IntervalOver := CostructuredArrow intervals (vertices x y)

/-- Keep the ordinal and encode its simplex. -/
def encode : Simplices x y ⥤ IntervalOver x y where
  obj a := CostructuredArrow.mk (Y := a.left) (probeEquiv _ x y a.hom)
  map {a b} f := CostructuredArrow.homMk f.left (by
    change probeMap (stdSimplex.map f.left) ≫ probeEquiv _ x y b.hom = probeEquiv _ x y a.hom
    rw [← probeEquiv_pre, CostructuredArrow.w f])

/-- Read the interval map back as a simplex, on the same ordinal. -/
def decode : IntervalOver x y ⥤ Simplices x y where
  obj a := CostructuredArrow.mk (Y := a.left) ((probeEquiv _ x y).symm a.hom)
  map {a b} f := CostructuredArrow.homMk f.left (by
    change stdSimplex.map f.left ≫ (probeEquiv _ x y).symm b.hom = (probeEquiv _ x y).symm a.hom
    apply (probeEquiv _ x y).injective
    rw [probeEquiv_pre, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact CostructuredArrow.w f)

/-- Decoding the encoded simplex is an isomorphism over the identity ordinal. -/
def unitAt (a : Simplices x y) : a ≅ (decode x y).obj ((encode x y).obj a) :=
  CostructuredArrow.isoMk (Iso.refl _) (by
    change stdSimplex.map (𝟙 _) ≫ (probeEquiv _ x y).symm (probeEquiv _ x y a.hom) = a.hom
    rw [Equiv.symm_apply_apply, CategoryTheory.Functor.map_id, Category.id_comp])

/-- Encoding the decoded interval map is an isomorphism over the identity ordinal. -/
def counitAt (a : IntervalOver x y) : (encode x y).obj ((decode x y).obj a) ≅ a :=
  CostructuredArrow.isoMk (Iso.refl _) (by
    change intervals.map (𝟙 _) ≫ a.hom = probeEquiv _ x y ((probeEquiv _ x y).symm a.hom)
    rw [Equiv.apply_symm_apply, CategoryTheory.Functor.map_id, Category.id_comp])

def unitComparison : 𝟭 _ ≅ encode x y ⋙ decode x y := NatIso.ofComponents (unitAt x y)
  (fun f ↦ CostructuredArrow.ext _ _ (by change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left; simp))

def counitComparison : decode x y ⋙ encode x y ≅ 𝟭 _ := NatIso.ofComponents (counitAt x y)
  (fun f ↦ CostructuredArrow.ext _ _ (by change f.left ≫ 𝟙 _ = 𝟙 _ ≫ f.left; simp))

/-- The comparison uses the same ordinal operators on both sides, including degeneracies. -/
def simplexComparison : Simplices x y ≌ IntervalOver x y :=
  CategoryTheory.Equivalence.mk (encode x y) (decode x y) (unitComparison x y) (counitComparison x y)

theorem encode_left {a b : Simplices x y} (f : a ⟶ b) : ((encode x y).map f).left = f.left := rfl

theorem encode_post_hom {Y : SSet.{u}} (h : X ⟶ Y) (a : Simplices x y) :
    ((encode (h.app _ x) (h.app _ y)).obj ((CostructuredArrow.map (rightMappingSpaceMap h x y)).obj a)).hom =
      ((encode x y).obj a).hom ≫ ambient h x y := probeEquiv_post h x y a.hom

/-- The comparison commutes with change of ambient simplicial set on the entire simplex category. -/
theorem encode_post {Y : SSet.{u}} (h : X ⟶ Y) :
    CostructuredArrow.map (rightMappingSpaceMap h x y) ⋙ encode (h.app _ x) (h.app _ y) =
      encode x y ⋙ CostructuredArrow.map (ambient h x y) := by
  apply CategoryTheory.Functor.ext
  case h_obj =>
    intro a
    exact congrArg (fun m : intervals.obj a.left ⟶ vertices (h.app _ x) (h.app _ y) ↦
      CostructuredArrow.mk (Y := a.left) m) (encode_post_hom x y h a)
  case h_map =>
    intro a b f
    apply CostructuredArrow.ext
    simp only [CostructuredArrow.comp_left, CostructuredArrow.eqToHom_left]
    change f.left = 𝟙 _ ≫ f.left ≫ 𝟙 _
    simp

end
end LeanFormalizations.Quasicategories.TwoPoint
