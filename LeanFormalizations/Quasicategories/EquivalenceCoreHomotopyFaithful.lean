module

public import LeanFormalizations.Quasicategories.CylinderMappingComponents
public import LeanFormalizations.Quasicategories.EquivalenceCoreKan

/-!
# Faithfulness on homotopy categories of the equivalence core

A homotopy between two edges of the core in the ambient quasicategory
already belongs to the core when the remaining side is degenerate.
-/

@[expose] public section

open CategoryTheory Opposite LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace SSet

/-- Lift an ambient source-degenerate homotopy triangle between edges in the
equivalence core to the same triangle in the core. -/
def equivalenceCoreLiftSourceHomotopy {X : SSet.{u}} {x y : (equivalenceCore X : SSet.{u}) _⦋0⦌}
    {e f : Edge x y}
    (t : Edge.CompStruct (Edge.id ((equivalenceCore X).ι.app _ x))
      (e.map (equivalenceCore X).ι) (f.map (equivalenceCore X).ι)) :
    Edge.CompStruct (Edge.id x) e f := by
  have hs : t.simplex ∈ (equivalenceCore X).obj (op ⦋2⦌) := by
    have face (j : Fin 3) : X.δ j t.simplex ∈ (equivalenceCore X).obj (op ⦋1⦌) := by
      fin_cases j
      · exact t.d₀.symm ▸ e.edge.property
      · exact t.d₁.symm ▸ f.edge.property
      · exact t.d₂.symm ▸ (Edge.id x).edge.property
    intro θ
    have hn : ¬ Function.Surjective θ.toOrderHom := by
      intro hsurj
      have := Fintype.card_le_of_surjective _ hsurj
      simp at this
    obtain ⟨j, α, rfl⟩ := SimplexCategory.eq_comp_δ_of_not_surjective θ hn
    rw [op_comp, CategoryTheory.Functor.map_comp_apply]
    exact face j α
  exact Edge.CompStruct.mk ⟨t.simplex, hs⟩
    (Subtype.ext t.d₂) (Subtype.ext t.d₀) (Subtype.ext t.d₁)

/-- The lift retains the original ambient 2-simplex. -/
@[simp]
theorem equivalenceCoreLiftSourceHomotopy_simplex {X : SSet.{u}}
    {x y : (equivalenceCore X : SSet.{u}) _⦋0⦌} {e f : Edge x y}
    (t : Edge.CompStruct (Edge.id ((equivalenceCore X).ι.app _ x))
      (e.map (equivalenceCore X).ι) (f.map (equivalenceCore X).ι)) :
    (equivalenceCoreLiftSourceHomotopy t).simplex.val = t.simplex := rfl

/-- The actual equivalence-core inclusion is faithful on fundamental categories. -/
theorem faithful_mapHomotopyCategory_equivalenceCore_ι (X : SSet.{u}) [X.Quasicategory] :
    (mapHomotopyCategory (equivalenceCore X).ι).Faithful := by
  let K := (equivalenceCore X : SSet.{u})
  let : K.KanComplex := kanComplex_equivalenceCore X
  constructor
  intro x y a b h
  obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom a
  obtain ⟨f, rfl⟩ := exists_edge_of_homotopyCategory_hom b
  let i := (equivalenceCore X).ι
  have hm : HomotopyCategory.homMk (e.map i) = HomotopyCategory.homMk (f.map i) := by
    exact (mapHomotopyCategory_map_homMk i e).symm.trans
      (h.trans (mapHomotopyCategory_map_homMk i f))
  obtain ⟨t⟩ := (homotopic_iff_homMk_eq _ _).mpr hm
  exact (homotopic_iff_homMk_eq e f).mp ⟨equivalenceCoreLiftSourceHomotopy t⟩

end SSet
