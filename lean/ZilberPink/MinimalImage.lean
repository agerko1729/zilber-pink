import Mathlib.Order.Minimal
import Mathlib.Order.Preorder.Finite
import Mathlib.Topology.GDelta.Basic
import ZilberPink.GenericImmersion
import ZilberPink.ProjectiveTopology

namespace ZilberPink.Coordinates.ProjectiveModel

open Set TopologicalSpace

variable {X : Type} [TopologicalSpace X] {n k : ℕ}

private theorem exists_separated_component [NoetherianSpace X] {E : Set X}
    (he : IsClosed E) (hne : E.Nonempty) :
    ∃ (Z : Subvariety X) (A : Set X), (Z : Set X) ⊆ E ∧ IsClosed A ∧
      E ⊆ (Z : Set X) ∪ A ∧ ¬ (Z : Set X) ⊆ A := by
  classical
  obtain ⟨S, hs, hcl, hir, heq⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible he
  obtain ⟨x, hx⟩ := hne
  obtain ⟨U, hu, _⟩ := heq ▸ hx
  obtain ⟨W, hw, hmax⟩ := hs.exists_maximal ⟨U, hu⟩
  let Z : Subvariety X := ⟨W, hir W hw, hcl W hw⟩
  let T := S \ {W}
  have hT : T.Finite := hs.subset fun _ h => h.1
  refine ⟨Z, ⋃₀ T, heq.symm ▸ subset_sUnion_of_mem hw, ?_, ?_, ?_⟩
  · rw [sUnion_eq_biUnion]
    exact hT.isClosed_biUnion fun A h => hcl A h.1
  · intro y hy
    obtain ⟨A, ha, hyA⟩ := heq ▸ hy
    by_cases h : A = W
    · exact Or.inl (h.subset hyA)
    · exact Or.inr ⟨A, ⟨ha, h⟩, hyA⟩
  · intro h
    have hsub : W ⊆ ⋃₀ (hT.toFinset : Set (Set X)) := by
      rw [hT.coe_toFinset]
      exact h
    obtain ⟨A, ha, hWA⟩ := isIrreducible_iff_sUnion_isClosed.mp (hir W hw) hT.toFinset
      (fun A ha => hcl A (hT.mem_toFinset.mp ha).1) hsub
    obtain ⟨haS, hne⟩ := hT.mem_toFinset.mp ha
    exact hne (Subset.antisymm (hmax haS hWA) hWA)

/-- If removing a proper closed condition makes the image meagre,
a minimal closed support has a component whose regular part,
away from the other components, still has nonmeagre image. -/
theorem exists_minimal_image_piece (M : ProjectiveModel X n) [IrreducibleSpace X]
    {Y : Subvariety X} {F : X → Vec k} {U D : Set X} (hD : IsClosed D) (hp : ¬ (Y : Set X) ⊆ D)
    (hn : ¬ IsMeagre (F '' ((Y : Set X) ∩ U))) (hm : IsMeagre (F '' (((Y : Set X) ∩ U) \ D))) :
    ∃ (E A : Set X) (Z : Subvariety X), IsClosed E ∧ E ⊆ (Y : Set X) ∧
      IsMeagre (F '' (((Y : Set X) ∩ U) \ E)) ∧ IsClosed A ∧ Z < Y ∧
      (Z : Set X) ⊆ E ∧ E ⊆ (Z : Set X) ∪ A ∧
      (∀ y ∈ (Z : Set X), y ∉ A → Nonempty (M.ImmersedPlot Z y (Order.height Z).toNat)) ∧
      ¬ IsMeagre (F '' (((Z : Set X) ∩ U) \ A)) := by
  letI := M.noetherian
  let S := (Y : Set X) ∩ U
  let P := fun E : Closeds X => (E : Set X) ⊆ (Y : Set X) ∩ D ∧ IsMeagre (F '' (S \ E))
  have hex : ∃ E, P E := by
    refine ⟨⟨_, Y.isClosed.inter hD⟩, Subset.rfl, hm.mono (image_mono ?_)⟩
    exact fun y hy => ⟨hy.1, fun h => hy.2 ⟨hy.1.1, h⟩⟩
  obtain ⟨E, ⟨hle, hout⟩, hmin⟩ := exists_minimal_of_wellFoundedLT P hex
  have hne : (E : Set X).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, diff_empty] at hout
    exact hn hout
  obtain ⟨Z, C, hZE, hc, hcov, hzc⟩ := exists_separated_component E.isClosed hne
  obtain ⟨B, hb, hzb, hplot⟩ := M.generic_immersedPlot Z
  let A := C ∪ B
  have ha : IsClosed A := hc.union hb
  have hza : ¬ (Z : Set X) ⊆ A := fun h =>
    ((isPreirreducible_iff_isClosed_union_isClosed.mp Z.isIrreducible.2) C B hc hb h).elim hzc hzb
  have hzy : Z < Y := lt_of_le_of_ne (hZE.trans (hle.trans inter_subset_left)) (fun he =>
    hp (he ▸ hZE.trans (hle.trans inter_subset_right)))
  have hcover : (E : Set X) ⊆ (Z : Set X) ∪ A := hcov.trans (union_subset_union_right _ subset_union_left)
  refine ⟨E, A, Z, E.isClosed, hle.trans inter_subset_left, hout, ha, hzy, hZE, hcover,
    fun y hy hn => hplot y hy (fun h => hn (Or.inr h)), ?_⟩
  intro hsmall
  let E' : Closeds X := ⟨(E : Set X) ∩ A, E.isClosed.inter ha⟩
  have hP : P E' := by
    refine ⟨inter_subset_left.trans hle, (hout.union hsmall).mono ?_⟩
    rintro _ ⟨y, ⟨hy, hy'⟩, rfl⟩
    by_cases h : y ∈ (E : Set X)
    · have hyA : y ∉ A := fun h' => hy' ⟨h, h'⟩
      exact Or.inr ⟨y, ⟨⟨(hcover h).resolve_right hyA, hy.2⟩, hyA⟩, rfl⟩
    · exact Or.inl ⟨y, ⟨hy, h⟩, rfl⟩
  have hsub : (E : Set X) ⊆ (E' : Set X) := hmin hP inter_subset_left
  exact hza (hZE.trans (hsub.trans inter_subset_right))

end ZilberPink.Coordinates.ProjectiveModel
