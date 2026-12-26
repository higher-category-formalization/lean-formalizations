/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Subpath

/-!
# Compressing paths in a cover with simply connected pieces

Adapted from Tau Ceti's `Path.exists_range_subset_homotopic` in
`AlgebraicTopology/FundamentalGroupoid/CoverGeneration.lean` at
`aa3cfad1274c06cff25f2b58848498b3c3f68d0f`. This version uses finite concatenation of subpaths.
-/

public section

open CategoryTheory FundamentalGroupoid Set Topology
open scoped unitInterval

namespace Path

variable {X : Type*} [TopologicalSpace X] {ι : Type*} {V : Set X} {W : ι → Set X}

private def RepresentedIn (U : Set X) {a b : FundamentalGroupoid X} (f : a ⟶ b) : Prop :=
  ∃ p : Path a.as b.as, range p ⊆ U ∧ f = Path.Homotopic.Quotient.mk p

private theorem RepresentedIn.source_mem {U : Set X} {a b : FundamentalGroupoid X} {f : a ⟶ b}
    (hf : RepresentedIn U f) : a.as ∈ U := by
  obtain ⟨p, hp, _⟩ := hf
  exact hp ⟨0, p.source⟩

private theorem RepresentedIn.target_mem {U : Set X} {a b : FundamentalGroupoid X} {f : a ⟶ b}
    (hf : RepresentedIn U f) : b.as ∈ U := by
  obtain ⟨p, hp, _⟩ := hf
  exact hp ⟨1, p.target⟩

private theorem representedIn_id {U : Set X} {a : FundamentalGroupoid X} (ha : a.as ∈ U) :
    RepresentedIn U (𝟙 a) :=
  ⟨Path.refl a.as, by rw [Path.refl_range]; exact singleton_subset_iff.2 ha, rfl⟩

private theorem RepresentedIn.comp {U : Set X} {a b c : FundamentalGroupoid X} {f : a ⟶ b} {g : b ⟶ c}
    (hf : RepresentedIn U f) (hg : RepresentedIn U g) : RepresentedIn U (f ≫ g) := by
  obtain ⟨p, hp, rfl⟩ := hf
  obtain ⟨q, hq, rfl⟩ := hg
  exact ⟨p.trans q, by rw [Path.trans_range]; exact union_subset hp hq, rfl⟩

private theorem RepresentedIn.inv {U : Set X} {a b : FundamentalGroupoid X} {f : a ⟶ b}
    (hf : RepresentedIn U f) : RepresentedIn U (CategoryTheory.inv f) := by
  obtain ⟨p, hp, rfl⟩ := hf
  refine ⟨p.symm, by rwa [Path.symm_range], ?_⟩
  rw [← Groupoid.inv_eq_inv, Path.Homotopic.Quotient.mk_symm]
  rfl

private def restrictTo {U : Set X} {a b : X} (p : Path a b) (hp : range p ⊆ U)
    (ha : a ∈ U) (hb : b ∈ U) : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ where
  toFun t := ⟨p t, hp ⟨t, rfl⟩⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private theorem RepresentedIn.replace {i : ι} (hW : IsSimplyConnected (W i))
    (hWV : IsPathConnected (W i ∩ V)) {a b : FundamentalGroupoid X} {f : a ⟶ b}
    (hf : RepresentedIn (W i) f) (ha : a.as ∈ V) (hb : b.as ∈ V) : RepresentedIn V f := by
  have ha' := hf.source_mem
  have hb' := hf.target_mem
  obtain ⟨p, hp, rfl⟩ := hf
  let hq := hWV.joinedIn a.as ⟨ha', ha⟩ b.as ⟨hb', hb⟩
  let q := hq.somePath
  have hqW : range q ⊆ W i := by rintro _ ⟨t, rfl⟩; exact (hq.somePath_mem t).1
  have hqV : range q ⊆ V := by rintro _ ⟨t, rfl⟩; exact (hq.somePath_mem t).2
  have : SimplyConnectedSpace (W i) := hW
  have H := (SimplyConnectedSpace.paths_homotopic (restrictTo p hp ha' hb')
    (restrictTo q hqW ha' hb')).map (ContinuousMap.subtypeVal (W i))
  have he : p.Homotopic q := H
  exact ⟨q, hqV, Quotient.sound he⟩

private structure Connector (V : Set X) (W : ι → Set X) {a b : FundamentalGroupoid X} (f : a ⟶ b) : Prop where
  target_mem : b.as ∈ V
  base : a.as ∈ V → RepresentedIn V f
  piece : ∀ i, a.as ∈ W i → RepresentedIn (W i) f

private theorem connector_id {a : FundamentalGroupoid X} (ha : a.as ∈ V) :
    Connector V W (𝟙 a) :=
  ⟨ha, representedIn_id, fun _ => representedIn_id⟩

private theorem exists_connector (hcover : ∀ x, V ∈ 𝓝 x ∨ ∃ i, W i ∈ 𝓝 x)
    (hW : ∀ i, IsSimplyConnected (W i)) (hWV : ∀ i, IsPathConnected (W i ∩ V))
    (hdisj : Pairwise fun i j => W i ∩ W j ⊆ V) (a : FundamentalGroupoid X) :
    ∃ (b : FundamentalGroupoid X) (f : a ⟶ b), Connector V W f := by
  by_cases ha : a.as ∈ V
  · exact ⟨a, 𝟙 a, connector_id ha⟩
  obtain hV | ⟨i, hi⟩ := hcover a.as
  · exact (ha (mem_of_mem_nhds hV)).elim
  obtain ⟨b, hb⟩ := (hWV i).nonempty
  let h := (hW i).isPathConnected.joinedIn a.as (mem_of_mem_nhds hi) b hb.1
  refine ⟨FundamentalGroupoid.mk b, Path.Homotopic.Quotient.mk h.somePath, hb.2, fun hV => (ha hV).elim, ?_⟩
  intro j hj
  obtain rfl : i = j := by
    by_contra hne
    exact ha (hdisj hne ⟨mem_of_mem_nhds hi, hj⟩)
  exact ⟨h.somePath, range_subset_iff.2 h.somePath_mem, rfl⟩

private def Compressible (V : Set X) (W : ι → Set X) {a b : FundamentalGroupoid X} (f : a ⟶ b) : Prop :=
  ∀ {a' b' : FundamentalGroupoid X} {e : a ⟶ a'} {e' : b ⟶ b'},
    Connector V W e → Connector V W e' → RepresentedIn V (CategoryTheory.inv e ≫ f ≫ e')

private theorem compressible_base {a b : FundamentalGroupoid X} {f : a ⟶ b} (hf : RepresentedIn V f) :
    Compressible V W f := fun he he' =>
  (he.base hf.source_mem).inv.comp (hf.comp (he'.base hf.target_mem))

private theorem compressible_piece {i : ι} (hW : IsSimplyConnected (W i)) (hWV : IsPathConnected (W i ∩ V))
    {a b : FundamentalGroupoid X} {f : a ⟶ b} (hf : RepresentedIn (W i) f) : Compressible V W f :=
  fun he he' =>
    ((he.piece i hf.source_mem).inv.comp (hf.comp (he'.piece i hf.target_mem))).replace hW hWV
      he.target_mem he'.target_mem

private theorem Compressible.comp {a b c : FundamentalGroupoid X} {f : a ⟶ b} {g : b ⟶ c}
    (hf : Compressible V W f) (hg : Compressible V W g)
    {b' : FundamentalGroupoid X} {e : b ⟶ b'} (he : Connector V W e) : Compressible V W (f ≫ g) := by
  intro a' c' ea ec ha hc
  simpa using (hf ha he).comp (hg he hc)

private theorem compressible_concat (hcover : ∀ x, V ∈ 𝓝 x ∨ ∃ i, W i ∈ 𝓝 x)
    (hW : ∀ i, IsSimplyConnected (W i)) (hWV : ∀ i, IsPathConnected (W i ∩ V))
    (hdisj : Pairwise fun i j => W i ∩ W j ⊆ V) {m : ℕ} (p : Fin (m + 1) → X)
    (F : (k : Fin m) → Path (p k.castSucc) (p k.succ))
    (hF : ∀ k, range (F k) ⊆ V ∨ ∃ i, range (F k) ⊆ W i) :
    Compressible V W (Path.Homotopic.Quotient.mk (Path.concat p F) :
      FundamentalGroupoid.mk (p 0) ⟶ FundamentalGroupoid.mk (p (Fin.last m))) := by
  induction m with
  | zero =>
    rw [Path.concat_zero]
    obtain hv | ⟨i, hi⟩ := hcover (p 0)
    · exact compressible_base (representedIn_id (mem_of_mem_nhds hv))
    · exact compressible_piece (hW i) (hWV i) (representedIn_id (mem_of_mem_nhds hi))
  | succ m ih =>
    rw [Path.concat_succ]
    change Compressible V W ((Path.Homotopic.Quotient.mk (Path.concat (p ∘ Fin.castSucc)
      (fun k => F k.castSucc)) : FundamentalGroupoid.mk (p 0) ⟶ _) ≫ Path.Homotopic.Quotient.mk (F (Fin.last m)))
    have hleft : Compressible V W
        (Path.Homotopic.Quotient.mk (Path.concat (p ∘ Fin.castSucc) (fun k => F k.castSucc)) :
          FundamentalGroupoid.mk (p 0) ⟶ FundamentalGroupoid.mk (p (Fin.last m).castSucc)) :=
      ih (p ∘ Fin.castSucc) (fun k => F k.castSucc) fun k => hF k.castSucc
    obtain ⟨b, e, he⟩ := exists_connector hcover hW hWV hdisj (FundamentalGroupoid.mk (p (Fin.last m).castSucc))
    have hright : Compressible V W (Path.Homotopic.Quotient.mk (F (Fin.last m)) :
        FundamentalGroupoid.mk (p (Fin.last m).castSucc) ⟶ FundamentalGroupoid.mk (p (Fin.last m).succ)) := by
      obtain hv | ⟨i, hi⟩ := hF (Fin.last m)
      · exact compressible_base ⟨_, hv, rfl⟩
      · exact compressible_piece (hW i) (hWV i) ⟨_, hi, rfl⟩
    intro a' b' ea eb ha hb
    exact Compressible.comp hleft hright he ha hb

/-- A path between points of the base of an open cover can be moved into the base if each other
piece is simply connected, meets the base in a path-connected set, and the pieces are disjoint
outside the base. The two endpoints are fixed by the path homotopy. -/
theorem homotopicInto_of_openCover (hcover : ∀ x, V ∈ 𝓝 x ∨ ∃ i, W i ∈ 𝓝 x)
    (hW : ∀ i, IsSimplyConnected (W i)) (hWV : ∀ i, IsPathConnected (W i ∩ V))
    (hdisj : Pairwise fun i j => W i ∩ W j ⊆ V) {a b : X} (ha : a ∈ V) (hb : b ∈ V)
    (γ : Path a b) : ∃ δ : Path a b, range δ ⊆ V ∧ γ.Homotopic δ := by
  let U : Option ι → Set I := fun o => interior (γ ⁻¹' (o.elim V W))
  have hU : univ ⊆ ⋃ i, U i := by
    intro t _
    obtain hv | ⟨i, hi⟩ := hcover (γ t)
    · exact mem_iUnion.2 ⟨none, mem_interior_iff_mem_nhds.2 (γ.continuous.continuousAt.preimage_mem_nhds hv)⟩
    · exact mem_iUnion.2 ⟨some i, mem_interior_iff_mem_nhds.2 (γ.continuous.continuousAt.preimage_mem_nhds hi)⟩
  obtain ⟨s, hs0, hm, ⟨m, hs1⟩, hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := U) (fun _ => isOpen_interior) hU
  let t : Fin (m + 1) → I := fun k => s k
  have ht0 : t 0 = 0 := hs0
  have ht1 : t (Fin.last m) = 1 := hs1 m le_rfl
  have hpiece (k : Fin m) : range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ V ∨
      ∃ i, range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ W i := by
    obtain ⟨i, hi⟩ := hs k
    have hi' : range (γ.subpath (t k.castSucc) (t k.succ)) ⊆ i.elim V W := by
      rw [Path.range_subpath_of_le _ _ _ (hm (by simp))]
      rintro _ ⟨s', hs', rfl⟩
      have hmem : s' ∈ γ ⁻¹' (i.elim V W) := interior_subset (hi (by simpa [t] using hs'))
      exact hmem
    cases i with
    | none => exact .inl hi'
    | some i => exact .inr ⟨i, hi'⟩
  have h : Compressible V W
      (Path.Homotopic.Quotient.mk (Path.concat (γ ∘ t) (fun k => γ.subpath (t k.castSucc) (t k.succ))) :
        FundamentalGroupoid.mk (γ (t 0)) ⟶ FundamentalGroupoid.mk (γ (t (Fin.last m)))) :=
    compressible_concat hcover hW hWV hdisj (γ ∘ t)
      (fun k => γ.subpath (t k.castSucc) (t k.succ)) hpiece
  have hc : (γ ∘ t) 0 ∈ V := by simpa [ht0] using ha
  have hd : (γ ∘ t) (Fin.last m) ∈ V := by simpa [ht1] using hb
  obtain ⟨δ, hδ, he⟩ := h (connector_id hc) (connector_id hd)
  have hcat := Path.Homotopic.concat_subpath γ t
  have hd' : (Path.concat (γ ∘ t) (fun k => γ.subpath (t k.castSucc) (t k.succ))).Homotopic δ :=
    Path.Homotopic.Quotient.exact (by simpa using he)
  have hsub := hcat.symm.trans hd'
  let h₀ : a = γ (t 0) := by simp [ht0]
  let h₁ : b = γ (t (Fin.last m)) := by simp [ht1]
  refine ⟨δ.cast h₀ h₁, by simpa only [Path.cast_coe] using hδ, ?_⟩
  have eq : (γ.subpath (t 0) (t (Fin.last m))).cast h₀ h₁ = γ := by
    ext r
    change (γ.subpath (t 0) (t (Fin.last m))) r = γ r
    have htime (s t : I) : s = 0 → t = 1 → (γ.subpath s t) r = γ r := by
      rintro rfl rfl
      exact congrArg (fun p : Path (γ 0) (γ 1) => p r) (Path.subpath_zero_one γ)
    exact htime _ _ ht0 ht1
  exact ⟨(hsub.some.pathCast h₀ h₁).cast eq rfl⟩

end Path
