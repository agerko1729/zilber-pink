import ZilberPink.RealOrbitEquations

/-!
# The real domain in polarized filtration frames

Among polarized flags whose torus lies in the group, a single
real orbit is relatively open. Every polarized limit of that
orbit also belongs to it. The containment locus itself can
include other orbits.
-/

namespace ZilberPink.Coordinates

open Filter Tensor Set
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {G : Set (Mat r)} {A B C : Mat r}

theorem Tensor.LineDetector.eventually_real_orbit_iff_at (D : LineDetector G) (hG : RationalGroup G)
    (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G)
    (hC : C ∈ polarizedFrames w a Q) (hm : C ∈ orbitFrames a (realIdentityGroup G) B) :
    ∀ᶠ A in 𝓝 C, A ∈ orbitFrames a (realIdentityGroup G) B ↔ A ∈ D.filteredFrames w a := by
  obtain ⟨hd, H, hH, he⟩ := hC
  have ht := D.torus_subset_of_filteredFrames hG hB.basis hT hH he
    (D.real_orbit_subset_filteredFrames hG hB hT hm)
  have hh : H ∈ orbitFrames a (realIdentityGroup G) B := by
    obtain ⟨_, T, h, hf⟩ := hm
    exact ⟨hH.basis, T, h, fun p => (he p).symm.trans (hf p)⟩
  rw [← hG.orbitFrames_eq_of_mem_real hB.basis hh]
  exact D.eventually_real_orbit_iff_filtered hG hH ht hd he

namespace RationalGroup

variable (hG : RationalGroup G)
include hG

/-- Near any frame in the containment locus, every frame of
that locus represents a flag in the same real orbit. -/
theorem eventually_same_real_orbit {C : polarizedFrames w a Q} (hC : C ∈ containmentLocus w a Q G) :
    ∀ᶠ A in 𝓝 C, A ∈ containmentLocus w a Q G → A.val ∈ orbitFrames a (realIdentityGroup G) C.val := by
  obtain ⟨H, hH, he, ht⟩ := hC
  have hn := hG.eventually_real_orbit_of_containment hH ht C.property.1 he
  have hs : C.val ∈ orbitFrames a (realIdentityGroup G) H :=
    ⟨C.property.1, 1, hG.one_mem_realIdentityGroup, fun p => by rw [one_mul, he]⟩
  rw [hG.orbitFrames_eq_of_mem_real hH.basis hs]
  exact (continuous_subtype_val.tendsto C).eventually hn

theorem isClosed_genericDomain (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G) :
    IsClosed (genericDomain w a Q G B) := by
  have hs := hG.genericDomain_subset_containmentLocus hB hT
  apply isClosed_of_closure_subset
  intro C hC
  have hc := closure_minimal hs (hG.isClosed_containmentLocus w a Q) hC
  obtain ⟨A, ha, hm⟩ := ((mem_closure_iff_frequently.mp hC).and_eventually
    (hG.eventually_same_real_orbit hc)).exists
  exact hG.mem_real_orbit_trans (hG.mem_real_orbit_symm C.property.1 (hm (hs ha))) ha

theorem isClopen_genericDomain (hB : Polarized w a Q B) (hT : hodgeTorus w a B ⊆ G) :
    IsClopen (Subtype.val ⁻¹' genericDomain w a Q G B : Set (containmentLocus w a Q G)) := by
  refine ⟨(hG.isClosed_genericDomain hB hT).preimage continuous_subtype_val, ?_⟩
  apply isOpen_iff_mem_nhds.mpr
  intro C hc
  filter_upwards [(continuous_subtype_val.tendsto C).eventually
    (hG.eventually_same_real_orbit C.property)] with A ha
  exact hG.mem_real_orbit_trans (ha A.property) hc

end RationalGroup

end ZilberPink.Coordinates
