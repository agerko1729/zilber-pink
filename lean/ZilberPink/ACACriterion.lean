import ZilberPink.ACAEnds
import ZilberPink.ACACoercive
import ZilberPink.DetectorFormats

/-!
# Applications of the logarithmic witness criterion

Polarizable limits or bounded isometry orbits give bounded witnesses.
For transported point groups only one detector per marking and point
needs to satisfy the criterion.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter Tensor Topology
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n r m k : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {l : Filter X} {i : X} {v : Word r m k → ℂ}

namespace LogFrameAt

variable (D : V.LogFrameAt l) (hv : IntegralVec v) (h : ∃ᶠ x in l, x ∈ V.orbitLocus i v)

include hv h

theorem boundedWitness_of_finite (hf : (copies (V.Q i) D.Q v).Finite) : D.BoundedWitness i v := by
  obtain ⟨C,hC⟩ := (hf.image norm).bddAbove
  refine ⟨C, (h.and_eventually (D.eventually_mem_iff (i := i) hv)).mono ?_⟩
  rintro x ⟨hx,he⟩
  obtain ⟨u,hu,hp⟩ := he.mp hx
  exact ⟨u,hu,hp,hC ⟨u,hu,rfl⟩⟩

theorem boundedWitness_of_polarized_limit {B : Mat r} (hB : B ∈ polarizedFrames V.weight V.label D.Q)
    (ht : Tendsto (fun x => D.F (D.t x) (D.L x)) l (𝓝 B)) : D.BoundedWitness i v := by
  obtain ⟨U,hU⟩ := finite_balanced_near_frame hB m k (pair m k (V.Q i) v v).re
  obtain ⟨C,hC⟩ := (U.finite_toSet.image norm).bddAbove
  refine ⟨C,(h.and_eventually ((D.eventually_mem_iff (i := i) hv).and (D.transport.and (ht.eventually hU)))).mono ?_⟩
  rintro x ⟨hx,he,⟨hd,e,he'⟩,hb⟩
  obtain ⟨u,hu,hp⟩ := he.mp hx
  have hi := integral_of_copy hv hu
  have hh := (V.polarized x x (V.covers x)).transport_isometry e he'.2.1
  have hm := hb _ hh (fun p => (he'.2.2 p).symm.trans (columnSpace_mul ..).symm)
    u hi ((D.passes_iff hi.real hd he').mp hp) (congrArg Complex.re (pair_of_copy hu)).le
  exact ⟨u,hu,hp,hC ⟨u,hm,rfl⟩⟩

end LogFrameAt

variable [IrreducibleSpace X] [CompactSpace T] (V) (hs : M.Smooth)
    {f : M.Points → T} (hf : IsInducing f)

include hs hf

theorem finite_orbitLocus_curve_of_logWitnesses (hd : sdim (whole X) ≤ 1)
    (hv : IntegralVec v) (h : V.LogWitnesses f i v) (hn : V.orbitLocus i v ≠ univ) :
    (V.orbitLocus i v).Finite := by
  letI := M.t1
  letI := M.noetherian
  have hc := V.isClosed_orbitLocus_of_logWitnesses hs hf hv h
  have hi : Function.Injective (ZilberPink.point : X → Subvariety X) := by
    intro x y he
    exact singleton_injective (congrArg (fun Z : Subvariety X => (Z : Set X)) he)
  exact ((finite_inside_curve hs.1 hd hc hn).preimage hi.injOn).subset
    (fun x hx => singleton_subset_iff.mpr hx)

theorem closedTransported_of_logWitnesses
    (h : ∀ i x, x ∈ V.patch i → ∃ D : LineDetector (V.markedGroup i x),
      (D.m,D.k) ∈ V.detectorFormats ∧ V.LogWitnesses f i D.v) : V.ClosedTransported := by
  intro i x hx
  obtain ⟨D,_,hD⟩ := h i x hx
  rw [V.transported_eq_orbitLocus hx D]
  exact V.isClosed_orbitLocus_of_logWitnesses hs hf D.integral hD

end ZilberPink.Coordinates.Variation
