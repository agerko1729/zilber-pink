import ZilberPink.MotionSpectrumValues
import ZilberPink.IntegralCentersRecover

/-!
# Nearby integral equations have exactly the central set of traces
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

open ScottMotion GaugeFamily

include H in
theorem HodgeChart.spectrum_level :
    ∀ᶠ t in 𝓝 0, BettiLevel S C W Q e V N t →
      spectrumAt (punctures v (source C t)) x.val (coeff W (source C t)) =
        spectrumAt P x.val (coeff W (source C 0)) := by
  obtain ⟨T,ht,hg⟩ := exists_generating_loops _ x
  let F := family C W v x.val N
  have hm := H.integral_match T ht
  have hv := H.moving T ht hg
  have hh := hm.self_of_nhds hv.self_of_nhds (H.integral_level.self_of_nhds H.level)
  have hr := H.regular_family.self_of_nhds
  have h₀ := spectrumAt_eq_words hv.self_of_nhds hr.fibers.self_of_nhds.1 hr.det
  change spectrumAt (H.deleted 0) x.val (coeff W (source C 0)) = _ at h₀
  have hc : H.deleted 0 = P := H.central
  rw [hc] at h₀
  filter_upwards [H.regular_family,hv,hm,H.integral_level] with t hr hv hm hi hl
  have he := spectrumAt_eq_words hv hr.fibers.self_of_nhds.1 hr.det
  change spectrumAt (punctures v (source C t)) x.val (coeff W (source C t)) = _ at he
  rw [he,h₀]
  have he' : wordTrace T (F.coeff t) (F.L t) = wordTrace T (F.coeff 0) (F.L 0) := by
    apply wordTrace_transport (M:=1) (by simp)
    intro γ hγ
    rw [mul_one,one_mul]
    exact (hm hv (hi hl) γ hγ).trans (hh γ hγ).symm
  exact congrArg range he'

include H in
theorem HodgeChart.recovered_spectrum (hx : IsAlgebraic ℚ x.val) :
    ∀ᶠ t in 𝓝 (unmark N p), Specialization.Specializes (base h r (unmark N p)) (base h r t) →
      IntegralAt W v x.val t → spectrumAt (punctures v (base h r t)) x.val (coeff W (base h r t)) =
        spectrumAt P x.val (coeff W (base h r (unmark N p))) := by
  obtain ⟨J,hJ,hrec⟩ := (H.recover_integral_near hx).self_of_nhds H.level
  rw [C.center] at hJ hrec
  have hc : source C 0 = base h r (unmark N p) := by rw [source,Function.comp_apply,C.center,base_unmark]
  rw [hc] at hrec
  filter_upwards [hrec,hJ.eventually H.spectrum_level] with t ht he hs hi
  obtain ⟨hl,ha⟩ := ht hs hi
  have h := he hl
  rwa [hc,ha] at h

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
