import ZilberPink.ComparisonImagesCompact
import ZilberPink.ComparisonImagesMarking

/-!
# Reference Hodge bases for all subvarieties meeting a compact set

The reference polarization can be chosen at any base point. Each
group-generic point admits a single integral marking for all formats.
The point need not itself lie in the compact set.
-/

namespace ZilberPink.Coordinates.Variation

open Set IntegralImages
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {K : Set M.Points}

theorem reference_bases_on_compact (hs : M.Smooth) (z : X) (hK : IsCompact K) :
    ∃ N : ℕ → ℕ → ℕ, ∀ Z : Subvariety X, (K ∩ M.value ⁻¹' (Z : Set X)).Nonempty →
      ∀ v ∈ (Z : Set X), V.dimPointLie v = V.data.g Z →
        V.MarkedBasisBound (V.Q z) v (fun m k => (2+V.intrinsicHeight Z)^N m k) := by
  classical
  choose a ha using fun x : M.Points => V.near_reference_bases hs z (M.value x)
  let U := fun x => {y : M.Points | ∀ Z : Subvariety X, M.value y ∈ (Z : Set X) →
    ∀ v ∈ (Z : Set X), V.dimPointLie v = V.data.g Z →
      V.MarkedBasisBound (V.Q z) v (fun m k => (2+V.intrinsicHeight Z)^(a x m k))}
  have hu (x) : U x ∈ 𝓝 x := (M.eventually_point_iff (M.value x) (fun y => y ∈ U x)).mpr (ha x)
  obtain ⟨S,_,hS⟩ := hK.elim_nhds_subcover U fun x _ => hu x
  refine ⟨fun m k => S.sup (fun x => a x m k),?_⟩
  rintro Z ⟨x,hx,hZ⟩ v hv hm
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hS hx)
  exact (hxy Z hZ v hv hm).mono fun m k =>
    Nat.pow_le_pow_right (by omega) (Finset.le_sup (f:=fun x => a x m k) hy)

variable {V} {W : Variation M s}

private theorem add_two {v b t : ℕ} (hb : 2 ≤ b) (hv : v ≤ b^t) : 2+v ≤ b^(3+t) := by
  have ha : 1 ≤ b^t := one_le_pow₀ (by omega)
  exact (show 2+v ≤ 3*b^t by omega).trans (mul_pow_le hb 3 t)

theorem LocalLinearLieImage.bases_on_compact (h : V.LocalLinearLieImage W) (hs : M.Smooth) (z : X) (hK : IsCompact K) :
    ∃ N : ℕ → ℕ → ℕ, ∀ Z : Subvariety X, (K ∩ M.value ⁻¹' (Z : Set X)).Nonempty →
      ∀ v ∈ (Z : Set X), W.dimPointLie v = W.data.g Z →
        W.MarkedBasisBound (W.Q z) v (fun m k => (2+V.intrinsicHeight Z)^N m k) := by
  obtain ⟨d,hd⟩ := h.height_on_compact hs hK
  obtain ⟨N,hN⟩ := W.reference_bases_on_compact hs z hK
  refine ⟨fun m k => (3+d)*N m k,fun Z hZ v hv hm => (hN Z hZ v hv hm).mono fun m k => ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (add_two (by omega) (hd Z hZ)) _

theorem LocalLinearLieImage.arithmetic_bases (h : V.LocalLinearLieImage W) (hs : M.Smooth) (z : X)
    (hK : IsCompact K) {A : Set (Subvariety X)} {d : ℕ}
    (hd : ∀ Z ∈ A, V.intrinsicHeight Z ≤ (2+M.chartCost Z)^d) :
    ∃ N : ℕ → ℕ → ℕ, ∀ Z ∈ A, (K ∩ M.value ⁻¹' (Z : Set X)).Nonempty →
      ∀ v ∈ (Z : Set X), W.dimPointLie v = W.data.g Z →
        W.MarkedBasisBound (W.Q z) v (fun m k => (2+M.chartCost Z)^N m k) := by
  obtain ⟨N,hN⟩ := h.bases_on_compact hs z hK
  refine ⟨fun m k => (3+d)*N m k,fun Z hZ he v hv hm => (hN Z he v hv hm).mono fun m k => ?_⟩
  rw [pow_mul]
  exact Nat.pow_le_pow_left (add_two (by omega) (hd Z hZ)) _

end
end ZilberPink.Coordinates.Variation
