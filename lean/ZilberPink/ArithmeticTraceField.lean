import ZilberPink.ArithmeticTraceKernel
import ZilberPink.RiemannArithmeticKrull

/-!
# One field for the substitution kernels of bounded rank
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel

open RiemannCover

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {z : X} {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [CompactSpace Γ]
    (α : Γ →* MulAut (M.LoopCompletion z)) (ha : ∀ g, Continuous (α g))

theorem exists_trace_field (hs : M.Smooth) (hc : ∀ y, Continuous (fun g => α g y))
    (f : Γ →* GalQ) (hi : Injective f) (hf : Continuous f) (ho : IsOpenMap f) (R : ℕ) :
    ∃ E : IntermediateField ℚ Kbar, FiniteDimensional ℚ E ∧ Normal ℚ E ∧
      E.fixingSubgroup ≤ f.range ∧ (E.fixingSubgroup.comap f).FiniteIndex ∧
      E.fixingSubgroup.comap f ≤ traceKernel α ha R := by
  haveI : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsGalois ℚ Kbar := ⟨⟩
  let S := traceKernel α ha R
  have hS : (S.map f : Set GalQ) ∈ 𝓝 1 :=
    (ho _ (isOpen_traceKernel α ha hs hc R)).mem_nhds ⟨1,S.one_mem,map_one _⟩
  obtain ⟨E,hE,hN,h⟩ := (krullTopology_mem_nhds_one_iff_of_normal ℚ Kbar _).mp hS
  letI := hE
  let H := E.fixingSubgroup.comap f
  haveI := H.quotient_finite_of_isOpen (E.fixingSubgroup_isOpen.preimage hf)
  refine ⟨E,hE,hN,?_,Subgroup.finiteIndex_of_finite_quotient,?_⟩
  · intro g hg
    obtain ⟨s,_,hs⟩ := h hg
    exact ⟨s,hs⟩
  intro g hg
  obtain ⟨s,hs,he⟩ := h hg
  exact hi he ▸ hs

end ProjectiveModel

end
end ZilberPink.Coordinates
