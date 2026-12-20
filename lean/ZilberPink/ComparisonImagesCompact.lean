import ZilberPink.ComparisonImagesLocal
import ZilberPink.ComplexTopology

/-!
# Uniform intrinsic heights on subvarieties meeting a compact set

A local Hodge representation suffices. No bound on the coefficients
of the representation over the entire base is required.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter IntegralImages
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s}

theorem LocalLinearLieImage.height_on_compact (h : V.LocalLinearLieImage W) (hs : M.Smooth)
    {K : Set M.Points} (hk : IsCompact K) :
    ∃ N : ℕ, ∀ Z : Subvariety X, (K ∩ M.value ⁻¹' (Z : Set X)).Nonempty →
      W.intrinsicHeight Z ≤ (2+V.intrinsicHeight Z)^N := by
  classical
  choose a ha using fun x : M.Points => h.near_height hs (M.value x)
  let U := fun x => {y : M.Points | ∀ Z : Subvariety X, M.value y ∈ (Z : Set X) →
    W.intrinsicHeight Z ≤ (2+V.intrinsicHeight Z)^(a x)}
  have hu (x) : U x ∈ 𝓝 x := (M.eventually_point_iff (M.value x) (fun y => y ∈ U x)).mpr (ha x)
  obtain ⟨S,_,hS⟩ := hk.elim_nhds_subcover U fun x _ => hu x
  refine ⟨S.sup a,?_⟩
  rintro Z ⟨x,hx,hZ⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hS hx)
  exact (hxy Z hZ).trans (Nat.pow_le_pow_right (by omega) (Finset.le_sup hy))

theorem LocalLinearLieImage.compact_height (h : V.LocalLinearLieImage W) (hs : M.Smooth)
    (hk : M.ClassicallyCompact) :
    ∃ N : ℕ, ∀ Z : Subvariety X, W.intrinsicHeight Z ≤ (2+V.intrinsicHeight Z)^N := by
  letI := M.compactSpace_points_iff.mpr hk
  obtain ⟨N,hN⟩ := h.height_on_compact hs isCompact_univ
  refine ⟨N,fun Z => hN Z ?_⟩
  obtain ⟨x,hx⟩ := Z.isIrreducible.1
  exact ⟨M.point x,mem_univ _,hx⟩

theorem LocalHodgeRepresentation.compact_height (h : V.LocalHodgeRepresentation W) (hs : M.Smooth)
    (hk : M.ClassicallyCompact) :
    ∃ N : ℕ, ∀ Z : Subvariety X, W.intrinsicHeight Z ≤ (2+V.intrinsicHeight Z)^N :=
  h.linearLieImage.compact_height hs hk

theorem LocalLinearLieImage.subpower_height_of_limit (h : V.LocalLinearLieImage W) (hs : M.Smooth)
    {l : Filter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {x : ℕ → X} {y : X}
    (hu : Tendsto u l atTop) (ht : Tendsto (M.point ∘ x) l (𝓝 (M.point y)))
    (hx : ∀ᶠ a in l, x a ∈ (Z a : Set X)) (hb : Subpower l (V.intrinsicHeight ∘ Z) u) :
    Subpower l (W.intrinsicHeight ∘ Z) u := by
  obtain ⟨N,hN⟩ := h.near_height hs y
  have hg := ht.eventually ((M.eventually_point_iff y (fun t => ∀ T : Subvariety X, M.value t ∈ (T : Set X) →
    W.intrinsicHeight T ≤ (2+V.intrinsicHeight T)^N)).mpr hN)
  have hc := (Subpower.add hu (subpower_const hu 2) hb).pow N
  intro k
  filter_upwards [hx,hg,hc k] with a ha he hle
  exact (Nat.pow_le_pow_left (he _ ha) k).trans hle

end
end ZilberPink.Coordinates.Variation
