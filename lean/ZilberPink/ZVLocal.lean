import ZilberPink.ZVParameter
import ZilberPink.ZVSmooth

/-!
# Local variation along a smooth family of markings

Uniform compact support and two derivatives at the
reference parameter suffice on a planar base.
-/

namespace ZilberPink.Energy.Cut

open Set Filter Function Hermitian
open scoped Topology

variable {T Ω F : Type*} {Θ : T → Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [TopologicalSpace Ω] [∀ t, TopologicalSpace (Θ t)] [Group F] {r : ℕ}
  {ρ : F →* Mat r} {X : FlatCover F Ω} {Y : ∀ t, FlatCover F (Θ t)}
  {a : T} {f : T → ℂ → ℂ} {K : Set ℂ}

theorem locally_lipschitz_of_smooth_motion (hne : (wholeValues X ρ).Nonempty)
    (hK : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ 2 (uncurry f) (a,z))
    (hfix : ∀ᶠ t in 𝓝 a, ∀ z ∉ K, f t z = z) (hid : f a = id)
    (hm : ∀ᶠ t in 𝓝 a, ∃ φ : MarkedMotion X (Y t), EqOn φ.forward.base (f t) X.base) :
    ∃ S ∈ 𝓝 a, ∃ L : NNReal, (∀ t ∈ S, (wholeValues (Y t) ρ).Nonempty) ∧
      LipschitzOnWith (36*‖wholeEnergy X ρ‖₊*L) (fun t => wholeEnergy (Y t) ρ) S ∧
      (0 < wholeEnergy X ρ → (∀ t ∈ S, 0 < wholeEnergy (Y t) ρ) ∧
        LipschitzOnWith (18*L) (fun t => Real.log (wholeEnergy (Y t) ρ)) S) := by
  obtain ⟨S,hS,L,hc,hL⟩ := uniform_motion_differential hK hf hfix hid
  refine ⟨_,inter_mem hS hm,L,lipschitz_wholeEnergy (f := f) (fun _ ht => ht.2) hne ?_ ?_⟩
  · exact fun t ht z _ => hc t ht.1 z
  · exact fun t ht s hs z _ => hL t ht.1 s hs.1 z

theorem continuousAt_of_smooth_motion (hne : (wholeValues X ρ).Nonempty)
    (hK : IsCompact K) (hf : ∀ z ∈ K, ContDiffAt ℝ 2 (uncurry f) (a,z))
    (hfix : ∀ᶠ t in 𝓝 a, ∀ z ∉ K, f t z = z) (hid : f a = id)
    (hm : ∀ᶠ t in 𝓝 a, ∃ φ : MarkedMotion X (Y t), EqOn φ.forward.base (f t) X.base) :
    ContinuousAt (fun t => wholeEnergy (Y t) ρ) a := by
  obtain ⟨S,hS,_,_,h,_⟩ := locally_lipschitz_of_smooth_motion hne hK hf hfix hid hm
  exact h.continuousOn.continuousAt hS

end ZilberPink.Energy.Cut
