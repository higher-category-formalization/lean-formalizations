module

import LeanFormalizations.Quasicategories.BaseChangeMappingSpaces
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

open CategoryTheory Limits Opposite MonoidalCategory HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.BaseChangeMappingSpacesTests

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev S : SSet.{0} := Λ[2, 1]
private abbrev P : Over S := Over.mk (𝟙 S)
private abbrev Q : Over S := Over.mk (fst S (I ⊗ I))
private abbrev F := baseChangeMappingSpaces P Q

-- A local section parametrized by Δ[1]. The target remembers the base point,
-- the freely chosen function of the local base, and the parameter itself.
private def family (U : Over S) (g : U.left ⟶ I) : I ⟶ F.obj (op U) :=
  let t := fst (pullback P.hom U.hom) I ≫ pullback.snd P.hom U.hom
  let q := lift (t ≫ U.hom) (lift (t ≫ g) (snd _ I))
  (sectionSpaceHomEquiv (pullback.snd Q.hom U.hom) (pullback.snd P.hom U.hom) I).symm
    ⟨pullback.lift q t (lift_fst ..), pullback.lift_snd ..⟩

private theorem family_fst (U : Over S) (g : U.left ⟶ I) :
    (sectionSpaceHomEquiv _ _ I (family U g)).val ≫ pullback.fst Q.hom U.hom =
      lift (fst _ I ≫ pullback.snd P.hom U.hom ≫ U.hom)
        (lift (fst _ I ≫ pullback.snd P.hom U.hom ≫ g) (snd _ I)) := by
  unfold family
  rw [Equiv.apply_symm_apply, pullback.lift_fst]
  simp only [Category.assoc]

private theorem restrict_family {T U : Over S} (k : T ⟶ U) (g : U.left ⟶ I) :
    family U g ≫ F.map k.op = family T (k.left ≫ g) := by
  apply (sectionSpaceHomEquiv (pullback.snd Q.hom T.hom) (pullback.snd P.hom T.hom) I).injective
  apply Subtype.ext
  apply pullback.hom_ext
  · erw [baseChangeMappingSpaces_map_fst P Q, family_fst, family_fst]
    simp [CartesianMonoidalCategory.comp_lift]
    erw [Over.whiskerLeft_left_snd_assoc (R := P) k, Over.whiskerLeft_left_snd_assoc (R := P) k, k.w]
    rfl
  · exact (baseChangeMappingSpaces_map_snd P Q k _).trans (sectionSpaceHomEquiv _ _ I _).property.symm

private abbrev sq := SSet.horn₂₁.isPushout.{0}
private abbrev left := Over.mk SSet.horn₂₁.ι₀₁.{0}
private abbrev right := Over.mk SSet.horn₂₁.ι₁₂.{0}
private abbrev vertex := Over.mk (SSet.stdSimplex.δ (0 : Fin 2) ≫ left.hom)
private abbrev i : vertex ⟶ left := Over.homMk (SSet.stdSimplex.δ (0 : Fin 2)) rfl
private abbrev j : vertex ⟶ right := Over.homMk (SSet.stdSimplex.δ (1 : Fin 2)) sq.w.symm
private abbrev endpoint : I ⟶ I := SSet.stdSimplex.isTerminalObj₀.from I ≫ i.left

-- The free coordinate is the identity on the first edge and the constant final vertex
-- on the second. These sections agree at their common vertex, not on the whole edges.
private theorem compatible : family left (𝟙 I) ≫ F.map i.op = family right endpoint ≫ F.map j.op := by
  erw [restrict_family, restrict_family, Category.comp_id]
  have e : j.left ≫ SSet.stdSimplex.isTerminalObj₀.from I = 𝟙 _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  simp only [endpoint, ← Category.assoc, e, Category.id_comp]

private abbrev pb := isPullback_restrictMappingSpace P Q sq
private def glued : I ⟶ sectionSpace Q.hom P.hom := pb.lift _ _ compatible

-- The lift has both requested restrictions, with their distinct local coordinates.
example : glued ≫ restrictMappingSpace P Q left = family left (𝟙 I) := pb.lift_fst ..
example : glued ≫ restrictMappingSpace P Q right = family right endpoint := pb.lift_snd ..

-- Right fibrancy of the coefficient alone suffices. Only the incoming base arrow on the
-- indicated side must be mono; the restriction has its domain on that side of the span.
example (A B : Over S) (hB : rightFibrations B.hom) :
    Fibration ((baseChangeMappingSpaces A B).map i.op) := by
  let : Mono i.left := inferInstanceAs (Mono (SSet.stdSimplex.δ (0 : Fin 2)))
  exact baseChangeMappingSpaces_map_fibration A B i hB

end

end LeanFormalizations.Quasicategories.BaseChangeMappingSpacesTests
