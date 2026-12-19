import ZilberPink.PeriodReachDimension
import ZilberPink.LiftBranchOrder

/-!
# Testing the singularity of the entire image on an arbitrary analytic parameter germ
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open ArcResolution DomainQuotient ComplexGerms
variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
  (hl : V.DomainLevel hs z Γ)
  {b : DomainQuotient Γ (V.hodgeDomain z)} {d k : ℕ}

include hl

theorem zerosAt_irregular_branch {f : Vec d → DomainQuotient Γ (V.hodgeDomain z)}
    {x : Vec d} (hf : BranchAnalytic f x)
    (hh : ∀ᶠ t in 𝓝 x, f t ∈ closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X))) :
    ZerosAt {t | ¬ Regular (closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)))
      (f t) (V.data.p (whole X)).toNat} x := by
  obtain ⟨k,⟨L⟩⟩ := V.exists_domainEmbeddingChart hs hΓ hl (f x)
  obtain ⟨P⟩ := V.embedded_periodClosure hs hΓ hl L
  have ha := (P.singular_zerosAt ⟨f x,⟨hh.self_of_nhds,L.mem⟩,rfl⟩).preimage (hf.2 L L.mem) rfl
  apply ha.congr
  filter_upwards [hh,hf.1.eventually (L.isOpen.eventually_mem L.mem)] with u hu hv
  have he := L.regular_iff hv hu (V.data.p (whole X)).toNat
  exact ⟨fun h hn => h.2 (he.mp hn),fun h => ⟨⟨f u,⟨hu,hv⟩,rfl⟩,fun h' => h (he.mpr h')⟩⟩
end
end ZilberPink.Coordinates.Variation
