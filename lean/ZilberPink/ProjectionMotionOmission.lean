import ZilberPink.ProjectionMotionSpectrum
import ZilberPink.ProjectionMotionIntegral
import ZilberPink.MotionSpectrumCriterion

/-!
# Local integral realizability of a single coefficient tuple propagates to all conjugates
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

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

open ScottMotion GaugeFamily Exceptional

include H in
theorem HodgeChart.omissions_of_integral (s : Fin l → Fin h) (hv : v = fun y => y ∘ s)
    (hx : IsAlgebraic ℚ x.val) (ha : RealizesNearby W s x.val (unmark N p)) : OmitsDisks V x := by
  subst v
  let z := unmark N p
  have hr := H.recovered_spectrum hx
  have hh : ∀ᶠ t in 𝓝 z, Specialization.Specializes z t →
      spectrumAt (Finset.univ.image (base h r t ∘ s)) x.val (coeff W (base h r t)) =
        spectrumAt P x.val (coeff W (base h r z)) := by
    filter_upwards [(analytic_base h r z).continuousAt.eventually (ha _ hr)] with t ht hs
    have h := specializes_base hs
    obtain ⟨y,hy,he,hi⟩ := ht h
    rw [← he] at h ⊢
    exact hy h hi
  obtain ⟨R,_⟩ := H.based.realized
  have he (σ : ArithmeticAut) := spectrum_orbit_of_near H.based hh hx σ
  apply (omitsDisks_iff_spectrum hx).mpr
  intro A d D hn σ y E hy
  rw [moved_eq D hn H.based.normal σ E hy R,moved_spectrum,← hy,σ.fix hx,he,bettiSpectrum_eq (x:=x) R]

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
