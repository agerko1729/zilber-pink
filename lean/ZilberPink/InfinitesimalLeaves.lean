import ZilberPink.InfinitesimalStratum

/-!
# Leaf charts on a normalized stratum at a local maximum of rank
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open Module ConstantRank
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    {g : Z → Space d l} {u : Z → Fin l → ℂ} {a : Z} {x : punctured P}

variable [FiniteDimensional ℂ Z]

/-- On a fixed splitting and spectrum stratum, the kernel
distribution has analytic product charts at local rank maxima.
No positivity or Hodge-locus assertion is made. -/
theorem stratum_leaves (hg : AnalyticAt ℂ g a) (hu : ContinuousAt u a) (he : punctures u a = P)
    (hs : ∀ᶠ b in 𝓝 a, OnProfile g u b) (x : punctured P)
    (hr : ∀ᶠ b in 𝓝 a, finrank ℂ (tangentMap g x.val b).range ≤ finrank ℂ (tangentMap g x.val a).range) :
    ∃ (S : Set (Path x x)) (_ : Fintype S), ProductChart (returns S g) a ∧ ∀ᶠ b in 𝓝 a,
      MovingTests (punctures u b) x S ∧ AnalyticAt ℂ (returns S g) b ∧
        (fderiv ℂ (returns S g) b).toLinearMap.ker = (tangentMap g x.val b).ker := by
  obtain ⟨S,hS,hk⟩ := stratum_kernel hg hu he hs x
  letI := hS
  have h₀ := hk.self_of_nhds
  refine ⟨S,hS,product_chart h₀.2.1 ?_,hk⟩
  have ht : ∀ᶠ b in 𝓝 a, finrank ℂ (fderiv ℂ (returns S g) b).toLinearMap.range =
      finrank ℂ (tangentMap g x.val b).range := by
    filter_upwards [hk] with b hb
    have h₁ := (fderiv ℂ (returns S g) b).toLinearMap.finrank_range_add_finrank_ker
    have h₂ := (tangentMap g x.val b).finrank_range_add_finrank_ker
    rw [hb.2.2] at h₁
    omega
  filter_upwards [ht,hr] with b hb hr
  exact hb.le.trans (hr.trans ht.self_of_nhds.ge)

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
