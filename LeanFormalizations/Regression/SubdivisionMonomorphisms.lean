import LeanFormalizations

open CategoryTheory MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories

/-- A proper nonconsecutive face, not merely a boundary generator. -/
theorem mono_sd_face02 :
    Mono (SSet.sd.map (SSet.stdSimplex.face.{0} ({0, 2} : Finset (Fin 3))).ι) :=
  mono_sd_map _

/-- The actual middle horn inclusion, not just an identity. -/
theorem anodyneExtensions_sd_horn21 :
    SSet.anodyneExtensions (SSet.sd.map (SSet.horn.{0} 2 1).ι) :=
  anodyneExtensions_sd_map (SSet.anodyneExtensions.horn_ι (n := 2) (1 : Fin 3))

private abbrev emptyPoint :
    ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0}) ⟶ Δ[0] :=
  (⊥ : (Δ[0] : SSet.{0}).Subcomplex).ι

private theorem emptyPoint_lifts_horns : SSet.modelCategoryQuillen.J.rlp emptyPoint := by
  intro A B i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨j⟩⟩ := hi
  constructor
  intro top _ _
  obtain ⟨k, hk⟩ := exists_ne j
  have hj : SSet.stdSimplex.obj₀Equiv.symm j ∈ (SSet.horn.{0} (n + 1) j).obj (op ⦋0⦌) := by
    apply SSet.face_le_horn k j hk
    rw [SSet.stdSimplex.obj₀Equiv_symm_mem_face_iff]
    simpa using Ne.symm hk
  exact (top.app (op ⦋0⦌) ⟨_, hj⟩).property.elim

private theorem emptyPoint_not_anodyne : ¬ SSet.anodyneExtensions emptyPoint := by
  intro h
  rw [SSet.anodyneExtensions_eq_llp_rlp] at h
  let _ : HasLiftingProperty emptyPoint emptyPoint :=
    h _ emptyPoint_lifts_horns
  have sq : CommSq (𝟙 _) emptyPoint emptyPoint (𝟙 _) := ⟨by simp⟩
  exact (sq.lift.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)).property.elim

-- The empty-face inclusion is a mono outside the anodyne class.
-- Its self-lifting square would give a vertex of the empty face.
example : Mono (SSet.sd.map emptyPoint) ∧ ¬ SSet.anodyneExtensions emptyPoint :=
  ⟨mono_sd_map emptyPoint, emptyPoint_not_anodyne⟩

#print axioms mono_sd_map
#print axioms anodyneExtensions_sd_map
#print axioms mono_sd_face02
#print axioms anodyneExtensions_sd_horn21
#print axioms emptyPoint_not_anodyne

end LeanFormalizations.Quasicategories
