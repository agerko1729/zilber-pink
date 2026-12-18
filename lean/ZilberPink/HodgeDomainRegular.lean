import ZilberPink.DomainParameter
import ZilberPink.HodgeDomain
import ZilberPink.RealOrbitRegular

/-!
# Dimension of a Mumford–Tate domain in flag charts

In the reference marking the domain is the real orbit through
a transported maximal point. This description gives all its
flag slices the generic Lie flag rank, including at special flags.
-/

namespace ZilberPink.Coordinates

open Set ComplexGerms DomainQuotient
open scoped Matrix.Norms.Elementwise

variable {r : ℕ} {G : Set (Mat r)} {a : Fin r → ℤ} {B C : Mat r}
    {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem frames_genericDomain (hB : Polarized w a Q B) (hQ : G ⊆ similitudeGroup Q) :
    frames (genericDomain w a Q G B) = orbitFrames a (realIdentityGroup G) B := by
  ext A
  constructor
  · rintro ⟨F, hF, rfl⟩
    exact hF
  · intro hA
    exact ⟨⟨A, real_orbit_subset_polarizedFrames hB hQ hA⟩, hA, rfl⟩

theorem RationalGroup.genericDomain_regular (hG : RationalGroup G)
    (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G) (hQ : G ⊆ similitudeGroup Q)
    (hC : C ∈ frames (genericDomain w a Q G B)) :
    RegularAt (flagSlice a (frames (genericDomain w a Q G B)) C) 1
      (Filtered.rank (parabolicSpace a B) (lieSpace hG)).toNat := by
  rw [frames_genericDomain hB hQ] at hC ⊢
  exact hG.regularAt_realOrbit_of_mem hB hT hC

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {Y : Subvariety X} {x i : X}

/-- Use a maximal point of the subvariety as the center in
any of its local markings. -/
theorem genericDomain_regular_of_max (hs : M.Smooth) (hx : x ∈ (Y : Set X)) (hi : x ∈ V.patch i)
    (hm : V.dimPointLie x = V.data.g Y)
    (C : genericDomain V.weight V.label (V.Q i) (V.markedGroup i x) (V.H i x)) :
    RegularAt (flagSlice V.label (frames (genericDomain V.weight V.label (V.Q i)
      (V.markedGroup i x) (V.H i x))) C.val.val) 1 (V.data.a Y).toNat := by
  rw [← V.orbit_of_max_group_smooth hs hx hm, V.chart_orbitRank hi]
  have hB := V.polarized i x hi
  exact (V.markedGroup_rational hi).genericDomain_regular hB (torus_le_pointGroup _ _ _)
    (pointGroup_le_similitudeGroup hB) ⟨C.val, C.property, rfl⟩

theorem genericGroup_le_similitudeGroup (hs : M.Smooth) (z : X) :
    V.genericGroup z ⊆ similitudeGroup (V.Q z) := by
  letI := M.pathConnected_points
  obtain ⟨x, _, hm⟩ := (V.group_isGreatest (whole X)).1
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  have he : V.genericGroup z = pointGroup V.weight V.label (V.transportedFrame γ).val :=
    (V.genericGroup_eq_transport hs hm γ).trans
      ((V.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm))
  rw [he]
  exact pointGroup_le_similitudeGroup (V.polarized_transportedFrame γ)

theorem hodgeDomain_regular (hs : M.Smooth) (z : X) (C : V.hodgeDomain z) :
    RegularAt (flagSlice V.label (frames (V.hodgeDomain z)) C.val.val) 1 (V.data.a (whole X)).toNat := by
  letI := M.pathConnected_points
  obtain ⟨x, hx, hm⟩ := (V.group_isGreatest (whole X)).1
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let B := (V.transportedFrame γ).val
  have hB := V.polarized_transportedFrame γ
  have hG := rational_pointGroup V.weight V.label B hB.basis
  have hr : Filtered.rank (parabolicSpace V.label B) (lieSpace hG) = V.data.a (whole X) := by
    rw [← V.orbit_of_max_group_smooth hs hx hm, V.chart_orbitRank (V.covers x)]
    unfold chartLieSpace
    rw [← orbitRank_eq_filtered, ← orbitRank_eq_filtered]
    apply congrArg (fun p => (maxRank r p : ℤ))
    funext k
    exact propext ((V.transportChange γ).domain_rank (fun _ => (columnSpace_mul _ _ _).symm)
      (fun _ => (columnSpace_mul _ _ _).symm)).symm
  let A := C.val.val
  have hc : A ∈ frames (V.hodgeDomain z) := ⟨C.val, C.property, rfl⟩
  change RegularAt (flagSlice V.label (frames (V.hodgeDomain z)) A) 1 _
  rw [V.hodgeDomain_eq_of_max hs hm γ] at hc ⊢
  rw [← hr]
  exact hG.genericDomain_regular hB (torus_le_pointGroup _ _ _) (pointGroup_le_similitudeGroup hB) hc

end Variation
end ZilberPink.Coordinates
