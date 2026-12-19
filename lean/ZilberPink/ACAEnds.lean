import ZilberPink.ACAWitness
import ZilberPink.ABPTensor
import ZilberPink.BoundaryAlgebraicity
import ZilberPink.SmoothCurves

/-!
# Closed tensor loci from one-variable charts at the ends

The compactification is only topological. A single-variable
period description is needed at the omitted points approached
by the prescribed orbit. If the orbit locus is proper, it lies
in a compact part of the base.
-/

namespace ZilberPink.Coordinates

open Topology Filter Set Tensor
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [IrreducibleSpace X] [TopologicalSpace T]
    {n r m k : ℕ} {M : ProjectiveModel X n} {f : M.Points → T}

namespace ProjectiveModel

omit [IrreducibleSpace X] in
theorem frequently_approach {b : T} {A : Set X} (hb : b ∈ closure (f '' (M.value ⁻¹' A))) :
    ∃ᶠ x in comap (f ∘ M.point) (𝓝 b), x ∈ A := by
  intro hn
  obtain ⟨S,hS,he⟩ := mem_comap.mp hn
  obtain ⟨_,⟨x,hx,rfl⟩,hs⟩ := ((mem_closure_iff_frequently.mp hb).and_eventually hS).exists
  exact he (a := M.value x) hs hx

theorem PlotAnalyticSet.eq_univ_of_approach {b : T} {A : Set X} (hA : M.PlotAnalyticSet A)
    (hs : M.Smooth) (hf : Continuous f) (hb : b ∈ closure (f '' (M.value ⁻¹' A)))
    (he : ∀ᶠ x in comap (f ∘ M.point) (𝓝 b), x ∈ A) : A = univ := by
  obtain ⟨S,hS,he⟩ := mem_comap.mp he
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp hS
  obtain ⟨_,hy,⟨x,_,rfl⟩⟩ := mem_closure_iff.mp hb U ho hu
  have hx : M.Near (M.value x) (· ∈ A) := by
    apply (M.eventually_point_iff (M.value x) (fun y => M.value y ∈ A)).mp
    exact ((hf.tendsto x).eventually (ho.mem_nhds hy)).mono fun y h => he (a := M.value y) (hU h)
  exact univ_subset_iff.mp (hA.subset_of_near (hs.2.analyticCover M.classicallyConnected) (mem_univ _) hx)

end ProjectiveModel

namespace Variation

variable (V : Variation M r) (hs : M.Smooth) [CompactSpace T] (hf : IsInducing f)
    {i : X} {v : Word r m k → ℂ}

/-- A common one-variable frame with a frequently bounded witness
at each omitted point approached by the orbit locus. -/
def LogWitnesses (f : M.Points → T) (i : X) (v : Word r m k → ℂ) : Prop :=
  ∀ b ∈ closure (f '' (M.value ⁻¹' V.orbitLocus i v)), b ∉ range f →
    ∃ D : V.LogFrameAt (comap (f ∘ M.point) (𝓝 b)), D.BoundedWitness i v

include hs hf

theorem compact_orbitLocus_of_logWitnesses (hv : IntegralVec v)
    (h : V.LogWitnesses f i v) (hn : V.orbitLocus i v ≠ univ) :
    IsCompact (M.value ⁻¹' V.orbitLocus i v) := by
  let A := V.orbitLocus i v
  have ha : M.PlotAnalyticSet A := V.analytic_orbitLocus i hv
  have hr : closure (f '' (M.value ⁻¹' A)) ⊆ range f := by
    intro b hb
    by_contra hn'
    obtain ⟨D,hD⟩ := h b hb hn'
    exact hn (ha.eq_univ_of_approach hs hf.continuous hb (D.eventually_mem_of_witness hv hD))
  exact (hf.isCompact_preimage' isClosed_closure.isCompact hr).of_isClosed_subset (ha.isClosed_points hs.2)
    (fun x hx => subset_closure (mem_image_of_mem f hx))

theorem isClosed_orbitLocus_of_logWitnesses (hv : IntegralVec v) (h : V.LogWitnesses f i v) :
    IsClosed (V.orbitLocus i v) := by
  by_cases he : V.orbitLocus i v = univ
  · rw [he]
    exact isClosed_univ
  exact ProjectiveModel.PlotAnalyticSet.isClosed_of_isCompact (V.analytic_orbitLocus i hv) hs.2
    (V.compact_orbitLocus_of_logWitnesses hs hf hv h he)

theorem closedTensorOrbits_of_logWitnesses
    (h : ∀ (i x : X), x ∈ V.patch i → ∀ (m k : ℕ) (v : Word r m k → ℂ),
      IntegralVec v → v ≠ 0 → Balanced V.weight V.label (V.H i x) v → V.LogWitnesses f i v) :
    V.ClosedTensorOrbits :=
  fun i x hx m k v hv hn hb => V.isClosed_orbitLocus_of_logWitnesses hs hf hv (h i x hx m k v hv hn hb)

end Variation
end ZilberPink.Coordinates
