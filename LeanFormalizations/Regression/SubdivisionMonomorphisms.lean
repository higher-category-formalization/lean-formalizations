import LeanFormalizations

open CategoryTheory MorphismProperty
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

end LeanFormalizations.Quasicategories
