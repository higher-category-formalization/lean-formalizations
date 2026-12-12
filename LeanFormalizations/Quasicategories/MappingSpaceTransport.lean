module

public import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
public import LeanFormalizations.Quasicategories.MappingSpacesKan
public import LeanFormalizations.Quasicategories.CylinderMappingFiberKan

/-!
# Transport between left and right mapping spaces

The two comparisons of [HTT §1.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap1sec2-language.tex#L158-L181)
have the same target, the cylinder fiber with 0 at the source and 1 at
the target. For quasicategories [Corollary 4.2.1.8](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec2-decomposition.tex#L135-L144)
makes both comparisons invertible in the Kan homotopy category.
Naturality then transports the homotopy-inverse test on the actual induced
maps, as needed for the point case of [Lemma 2.4.5.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L794-L826).
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {X Y Z : SSet.{u}}

/-- Ambient maps act on left mapping spaces by postcomposing the join extension. -/
def leftMappingSpaceMap (f : X ⟶ Y) (x y : X _⦋0⦌) :
    leftMappingSpace x y ⟶ leftMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) := by
  let T := leftMappingSpace x y
  let a := leftMappingSpaceHomEquiv T x y (𝟙 T)
  refine (leftMappingSpaceHomEquiv T _ _).symm ⟨a.val ≫ f, ?_, ?_⟩
  · rw [← Category.assoc, a.property.1, SSet.const_comp]
  · rw [← Category.assoc, a.property.2, SSet.const_comp]

/-- The formula for every probe, with the point on the left of the join. -/
theorem leftMappingSpaceMap_homEquiv {T : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌)
    (g : T ⟶ leftMappingSpace x y) :
    (leftMappingSpaceHomEquiv T _ _ (g ≫ leftMappingSpaceMap f x y)).val =
      (leftMappingSpaceHomEquiv T x y g).val ≫ f := by
  rw [leftMappingSpaceHomEquiv_naturality]
  have h := leftMappingSpaceHomEquiv_naturality x y g (𝟙 _)
  rw [Category.comp_id] at h
  rw [h, leftMappingSpaceMap, Equiv.apply_symm_apply]
  exact (Category.assoc _ _ _).symm

/-- The ambient identity induces the identity. -/
theorem leftMappingSpaceMap_id (x y : X _⦋0⦌) : leftMappingSpaceMap (𝟙 X) x y = 𝟙 _ := by
  apply (leftMappingSpaceHomEquiv (leftMappingSpace x y) x y).injective
  apply Subtype.ext
  simpa only [Category.id_comp, Category.comp_id] using!
    leftMappingSpaceMap_homEquiv (𝟙 X) x y (𝟙 (leftMappingSpace x y))

/-- The induced maps of left mapping spaces preserve composition. -/
theorem leftMappingSpaceMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) (x y : X _⦋0⦌) :
    leftMappingSpaceMap (f ≫ g) x y =
      leftMappingSpaceMap f x y ≫ leftMappingSpaceMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) := by
  let T := leftMappingSpace x y
  apply (leftMappingSpaceHomEquiv T ((f ≫ g).app (op ⦋0⦌) x) ((f ≫ g).app (op ⦋0⦌) y)).injective
  apply Subtype.ext
  have hfg := leftMappingSpaceMap_homEquiv (f ≫ g) x y (𝟙 T)
  have hf := leftMappingSpaceMap_homEquiv f x y (𝟙 T)
  rw [Category.id_comp] at hfg hf
  exact hfg.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ g) hf.symm).trans (leftMappingSpaceMap_homEquiv g _ _ _).symm))

/-- Naturality of the prefix comparison for every ambient simplicial map. -/
theorem leftMappingSpaceToCylinderFiber_naturality (f : X ⟶ Y) (x y : X _⦋0⦌) :
    leftMappingSpaceToCylinderFiber x y ≫ cylinderMappingFiberMap f x y =
      leftMappingSpaceMap f x y ≫ leftMappingSpaceToCylinderFiber
        (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro u
  let a := SSet.yonedaEquiv.symm u
  have ha : SSet.yonedaEquiv a = u := Equiv.apply_symm_apply _ _
  rw [← ha, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  congr 1
  apply (cylinderMappingFiberHomEquiv _ _).injective
  apply Subtype.ext
  simp only [← Category.assoc]
  rw [cylinderMappingFiberMap_homEquiv, leftMappingSpaceToCylinderFiber_computation,
    leftMappingSpaceToCylinderFiber_computation, leftMappingSpaceMap_homEquiv, Category.assoc]

open KanHomotopyCategory

variable [X.Quasicategory] [Y.Quasicategory]

/-- The right mapping space as an object of the Kan homotopy category. -/
abbrev rightMappingKan (x y : X _⦋0⦌) : KanHomotopyCategory.{u} :=
  ⟨rightMappingSpace x y, rightMappingSpace_kanComplex x y⟩

/-- The left mapping space as an object of the Kan homotopy category. -/
abbrev leftMappingKan (x y : X _⦋0⦌) : KanHomotopyCategory.{u} :=
  ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩

/-- The common fixed-endpoint cylinder as an object of the Kan homotopy category. -/
abbrev cylinderMappingKan (x y : X _⦋0⦌) : KanHomotopyCategory.{u} :=
  ⟨cylinderMappingFiber x y, cylinderMappingFiber_kanComplex x y⟩

private theorem leftComparison_isIso (x y : X _⦋0⦌) :
    IsIso (classOf (X := leftMappingKan x y) (Y := cylinderMappingKan x y)
      (leftMappingSpaceToCylinderFiber x y)) :=
  (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x y)

/-- The right and left mapping spaces are isomorphic in the Kan homotopy category
via the two comparisons with the same cylinder. -/
def rightLeftMappingIso (x y : X _⦋0⦌) : rightMappingKan x y ≅ leftMappingKan x y := by
  let r := classOf (X := rightMappingKan x y) (Y := cylinderMappingKan x y)
    (rightMappingSpaceToCylinderFiber x y)
  let l := classOf (X := leftMappingKan x y) (Y := cylinderMappingKan x y)
    (leftMappingSpaceToCylinderFiber x y)
  have : IsIso r := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y)
  have : IsIso l := leftComparison_isIso x y
  exact asIso r ≪≫ (asIso l).symm

/-- The isomorphism identifies the two actual comparisons with the cylinder. -/
theorem rightLeftMappingIso_hom_comp (x y : X _⦋0⦌) :
    (rightLeftMappingIso x y).hom ≫ classOf (Y := cylinderMappingKan x y)
      (leftMappingSpaceToCylinderFiber x y) =
    classOf (X := rightMappingKan x y) (Y := cylinderMappingKan x y)
      (rightMappingSpaceToCylinderFiber x y) := by
  have := leftComparison_isIso x y
  simp [rightLeftMappingIso]

/-- Naturality of the isomorphism for the ordinary homotopy classes of the two
induced simplicial maps, with the same ordered vertices on both sides. -/
theorem rightLeftMappingIso_naturality (f : X ⟶ Y) (x y : X _⦋0⦌) :
    (rightLeftMappingIso x y).hom ≫
      classOf (Y := leftMappingKan (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y))
        (leftMappingSpaceMap f x y) =
      classOf (X := rightMappingKan x y) (rightMappingSpaceMap f x y) ≫
        (rightLeftMappingIso (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).hom := by
  let x' := f.app (op ⦋0⦌) x
  let y' := f.app (op ⦋0⦌) y
  have := leftComparison_isIso x' y'
  apply (cancel_mono (classOf (X := leftMappingKan x' y') (Y := cylinderMappingKan x' y')
    (leftMappingSpaceToCylinderFiber x' y'))).mp
  rw [Category.assoc, Category.assoc, rightLeftMappingIso_hom_comp,
    ← classOf_comp, ← classOf_comp, ← leftMappingSpaceToCylinderFiber_naturality,
    ← rightMappingSpaceToCylinderFiber_naturality,
    classOf_comp (Y := cylinderMappingKan x y), ← Category.assoc, rightLeftMappingIso_hom_comp,
    ← classOf_comp]

/-- An ambient map induces a simplicial homotopy equivalence on the left mapping
space exactly when it does on the right mapping space for the same ordered pair. -/
theorem hasSimplicialHomotopyInverse_leftMappingSpaceMap_iff_rightMappingSpaceMap
    (f : X ⟶ Y) (x y : X _⦋0⦌) :
    HasSimplicialHomotopyInverse (leftMappingSpaceMap f x y) ↔
      HasSimplicialHomotopyInverse (rightMappingSpaceMap f x y) := by
  let x' := f.app (op ⦋0⦌) x
  let y' := f.app (op ⦋0⦌) y
  rw [← isIso_classOf_iff_hasSimplicialHomotopyInverse (X := leftMappingKan x y)
      (Y := leftMappingKan x' y'),
    ← isIso_classOf_iff_hasSimplicialHomotopyInverse (X := rightMappingKan x y)
      (Y := rightMappingKan x' y'),
    ← isIso_comp_left_iff (rightLeftMappingIso x y).hom, rightLeftMappingIso_naturality,
    isIso_comp_right_iff]

end

end LeanFormalizations.Quasicategories
