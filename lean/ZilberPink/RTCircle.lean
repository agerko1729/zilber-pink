import ZilberPink.RTRatio
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Separation.Connected

/-!
# Extension of an intertwiner for rotated monodromy

The finite scalar ambiguity over an irreducible normal
subgroup disappears on a connected parameter space when
the ratios vary continuously and agree at one parameter.
-/

namespace ZilberPink.Arithmetic

open Set

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (N : Subgroup G) [N.Normal]
    [Representation.IsIrreducible (ρ.comp N.subtype)]

theorem intertwines_of_normal_twist {A : Type*} [TopologicalSpace A] [PreconnectedSpace A]
    (σ : A → Representation ℂ G V) (B : A → V ≃ₗ[ℂ] V) (a₀ : A)
    (hN : ∀ a u, u ∈ N → ∀ v, B a (ρ u v) = σ a u (B a v))
    (hd : ∀ a g, (σ a g).det = (ρ g).det)
    (hc : ∀ g v, Continuous (fun a => twistRatio ρ (σ a) (B a) g v))
    (h₀ : ∀ g v, B a₀ (ρ g v) = σ a₀ g (B a₀ v)) :
    ∀ a g v, B a (ρ g v) = σ a g (B a v) := by
  classical
  nontriviality V
  have hn : 0 < Module.finrank ℂ V := Module.finrank_pos
  intro a g
  apply (twistRatio_eq_one_iff ρ (σ a) (B a) g).mp
  have he := (twistRatio_eq_one_iff ρ (σ a₀) (B a₀) g).mpr (h₀ g)
  rw [← he]
  refine LinearMap.ext fun v => ?_
  let f := fun t => twistRatio ρ (σ t) (B t) g v
  have hf : (range f).Finite := by
    let L := Polynomial.nthRootsFinset (Module.finrank ℂ V) (1 : ℂ)
    refine (L.finite_toSet.image (fun c => c • v)).subset ?_
    rintro _ ⟨t, rfl⟩
    obtain ⟨c, hu, hr⟩ := twistRatio_scalar ρ (σ t) (B t) g N (hN t) (hd t g)
    exact ⟨c, (Polynomial.mem_nthRootsFinset hn 1).mpr hu, (LinearMap.congr_fun hr v).symm⟩
  by_contra h
  exact (isPreconnected_range (hc g v)).infinite_of_nontrivial
    ⟨_, mem_range_self a, _, mem_range_self a₀, h⟩ hf

/-- The circle family starts at the original connection with
the identity as intertwiner. -/
theorem intertwines_of_circle_twist (σ : Circle → Representation ℂ G V) (B : Circle → V ≃ₗ[ℂ] V)
    (hN : ∀ a u, u ∈ N → ∀ v, B a (ρ u v) = σ a u (B a v))
    (hd : ∀ a g, (σ a g).det = (ρ g).det)
    (hc : ∀ g v, Continuous (fun a => twistRatio ρ (σ a) (B a) g v))
    (hσ : σ 1 = ρ) (hB : B 1 = LinearEquiv.refl ℂ V) :
    ∀ a g v, B a (ρ g v) = σ a g (B a v) :=
  intertwines_of_normal_twist ρ N σ B 1 hN hd hc (by simp only [hB, hσ, LinearEquiv.refl_apply, implies_true])

end ZilberPink.Arithmetic
