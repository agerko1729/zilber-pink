import ZilberPink.AdherenceExit

/-!
# Local constancy for arbitrarily many characters on one open set
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {X C I : Type} [TopologicalSpace X] [TopologicalSpace C] [LocPathConnectedSpace C]
    {Y : I → Type} {P : X → ∀ i, Y i} {W K : Set X} {f : C → X}

/-- Local constancy can be checked separately for every index. All the
indices must have the same open domain of local constancy. -/
theorem locally_constant_joint (hf : Continuous f) (ho : IsOpen W)
    (h : ∀ i c, f c ∈ W → ∀ᶠ b in 𝓝 c, P (f b) i = P (f c) i) {x : C} (hx : f x ∈ W) :
    ∀ᶠ b in 𝓝 x, P (f b) = P (f x) := by
  filter_upwards [pathComponentIn_mem_nhds ((ho.preimage hf).mem_nhds hx)] with v hv
  obtain ⟨γ,hγ⟩ := (show JoinedIn (f ⁻¹' W) x v from hv)
  funext i
  have ht : IsLocallyConstant (fun t => P (f (γ t)) i) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun t =>
      γ.continuous.continuousAt.eventually (h i _ (hγ t))
  simpa only [γ.target,γ.source] using ht.apply_eq_of_preconnectedSpace 1 0

theorem exitsWith_joint [PreconnectedSpace C] (hf : Continuous f) (ho : IsOpen W)
    (hk : ∀ c, f c ∈ W → f c ∈ K) (he : ∃ c, f c ∉ W)
    (h : ∀ i c, f c ∈ W → ∀ᶠ b in 𝓝 c, P (f b) i = P (f c) i) (a : C) :
    ExitsWith W K P (f a) :=
  ⟨C,inferInstance,inferInstance,f,hf,⟨a,rfl⟩,he,fun c hc => ⟨hk c hc,locally_constant_joint hf ho h hc⟩⟩
end
end ZilberPink.ComplexGerms
