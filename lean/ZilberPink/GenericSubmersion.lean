import ZilberPink.FiberRankBound
import ZilberPink.GenericImmersion
import ZilberPink.MinimalImage
import ZilberPink.RegularImage
import ZilberPink.ZariskiDensity

/-!
# Transferring submersion to the regular locus

If the image of a subvariety on a classical open set is nonmeagre,
a full-dimensional chart off any proper algebraic exceptional set
has surjective differential. Otherwise a fiber near a regular point
of a smaller subvariety would be confined to that smaller variety.
The fiber dimension bound rules this out.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n k : ℕ}
    {M : ProjectiveModel X n} {Y : Subvariety X}

theorem exists_full_sheet (M : ProjectiveModel X n) {x : X} (hx : x ∈ (Y : Set X)) :
    ∃ A : M.RegularSheet Y x, closure A.S = M.value ⁻¹' (Y : Set X) := by
  obtain ⟨E, hE, hn, hplot⟩ := M.generic_immersedPlot Y
  let S := M.value ⁻¹' ((Y : Set X) \ E)
  have he : closure S = M.value ⁻¹' (Y : Set X) := M.closure_diff hE hn
  refine ⟨⟨S, E, hE, fun _ ht => ht.2, he.symm ▸ hx, M.near_of_forall x ?_⟩, he⟩
  intro y hy hyE
  rw [he] at hy ⊢
  obtain ⟨P⟩ := hplot y hy hyE
  exact ⟨P, P.lands⟩

/-- Removing a proper algebraic subset cannot turn a nonmeagre
holomorphic image into a meagre one. -/
theorem nonmeagre_image_diff (hs : M.Smooth)
    {F : X → Vec k} {U D : Set X} (ho : IsOpen (M.value ⁻¹' U)) (hf : ∀ y ∈ U, M.GermAnalytic F y)
    (hn : ¬ IsMeagre (F '' ((Y : Set X) ∩ U))) (hD : IsClosed D) (hy : ¬ (Y : Set X) ⊆ D) :
    ¬ IsMeagre (F '' (((Y : Set X) ∩ U) \ D)) := by
  intro hm
  obtain ⟨E, A, Z, _, _, hE, hA, hlt, _, hsub, hreg, hz⟩ :=
    exists_minimal_image_piece M hD hy hn hm
  have ha : IsOpen (M.value ⁻¹' (U \ A)) := ho.sdiff (hA.preimage M.continuous_value)
  have heq : (Z : Set X) ∩ (U \ A) = ((Z : Set X) ∩ U) \ A := by ext; simp [and_assoc]
  obtain ⟨x, hx, hne, B, hb⟩ :=
    exists_submersion_of_nonmeagre M (Y := Z) (F := F) ha (fun y h => hf y h.1)
      (fun y h => hreg y h.1 h.2.2) hE (by rwa [heq])
  obtain ⟨S, hS⟩ := M.exists_full_sheet (hlt.le hx.1)
  have hnear : M.Near x (fun y => M.point y ∈ closure S.S → F y = F x → y ∈ (Z : Set X)) := by
    have h := (M.isOpen_points_iff _).mp ha x hx.2
    refine h.mono fun y hv hy he => ?_
    have hyy : y ∈ (Y : Set X) := by rwa [hS] at hy
    have he' : y ∈ E := by
      by_contra he'
      exact hne ⟨y, ⟨⟨hyy, hv.1⟩, he'⟩, he⟩
    exact (hsub he').resolve_right hv.2
  have hr (y : X) (P : M.ImmersedPlot Y y (Order.height Y).toNat) :
      (finrank ℂ (fderiv ℂ (F ∘ P.g) 0).toLinearMap.range : ℤ) ≤ k := by
    have h := (fderiv ℂ (F ∘ P.g) 0).toLinearMap.range.finrank_le
    simpa only [Vec, finrank_pi, Fintype.card_fin] using (Int.ofNat_le.mpr h)
  obtain ⟨P⟩ := hs.2.exists_local_plot x
  have h := S.fiber_rank_bound P B.toLocalPlot (hf x hx.2.1) hnear (M.near_of_forall x hr)
  have ht : (fderiv ℂ (F ∘ B.g) 0).toLinearMap.range = ⊤ := LinearMap.range_eq_top.mpr hb
  rw [ht, finrank_top, finrank_pi, Fintype.card_fin] at h
  have := sdim_strictMono hs.1 hlt
  omega

/-- A nonmeagre image forces surjectivity on a full-dimensional
plot centered outside any prescribed proper closed set. -/
theorem exists_generic_submersion (hs : M.Smooth)
    {F : X → Vec k} {U E : Set X} (ho : IsOpen (M.value ⁻¹' U)) (hf : ∀ y ∈ U, M.GermAnalytic F y)
    (hn : ¬ IsMeagre (F '' ((Y : Set X) ∩ U))) (he : IsClosed E) (hy : ¬ (Y : Set X) ⊆ E) :
    ∃ y ∈ (Y : Set X) ∩ U, y ∉ E ∧ ∃ B : M.ImmersedPlot Y y (Order.height Y).toNat,
      Function.Surjective (fderiv ℂ (F ∘ B.g) 0) := by
  obtain ⟨D, hD, hD', hp⟩ := M.generic_immersedPlot Y
  have h : ¬ (Y : Set X) ⊆ E ∪ D := fun hsub =>
    ((isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2) E D he hD hsub).elim hy hD'
  have hh := nonmeagre_image_diff hs ho hf hn (he.union hD) h
  have ha : IsOpen (M.value ⁻¹' (U \ (E ∪ D))) := ho.sdiff ((he.union hD).preimage M.continuous_value)
  have heq : (Y : Set X) ∩ (U \ (E ∪ D)) = ((Y : Set X) ∩ U) \ (E ∪ D) := by ext; simp [and_assoc]
  obtain ⟨x, hx, _, B, hb⟩ :=
    exists_submersion_of_nonmeagre M (Y := Y) (F := F) ha (fun y h => hf y h.1)
      (fun y h => hp y h.1 fun hh => h.2.2 (Or.inr hh)) IsMeagre.empty (by rwa [heq])
  exact ⟨x, ⟨hx.1, hx.2.1⟩, fun h => hx.2.2 (Or.inl h), B, hb⟩

end ZilberPink.Coordinates.ProjectiveModel
