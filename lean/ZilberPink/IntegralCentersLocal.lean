import ZilberPink.IntegralCentersPositive
import ZilberPink.StrataTubeObstruction
import ZilberPink.TubeModelApproach

/-!
# Testing local persistence on ordered punctures of a single plane
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

open PathCover Fuchsian Fuchsian.Infinitesimal Equations.Filtered

/-- One generating set suffices. The witness on the nearby plane
retains the integral marking, weight, indices and polarized form. -/
def LocalMarks (u : Vec k) : Prop :=
  ∀ (P : Finset ℂ), Finset.univ.image u = P →
    ∀ (r : ℕ) (V : Variation (AffineLine.model P) r) (x : punctured P), IsAlgebraic ℚ x.val →
      V.weight = 0 → V.FullMonodromyLie (AffineLine.smooth P) (ClosedFamily.mark x) →
      ∃ R : Set (Path x x), R.Finite ∧ Generates R ∧
        ∀ᶠ v in 𝓝 u, Specialization.Specializes u v → Carries V x R (Finset.univ.image v)

theorem localMarks_of_curve (u : Vec k) (hi : Finset.univ.image u ∉ isolatedConfigurations)
    {l : ℕ} (A : Specialization.Chart u l) (hk : l ≤ 1) : LocalMarks u := by
  rintro P rfl r V x hx _ _
  obtain ⟨R,hr,hg⟩ := exists_generating_loops _ x
  exact ⟨R,hr,hg,carries_of_curve (s:=id) V hx hr hg rfl hi A hk⟩

def Envelope.poleTuple (b : D.T.M.Points) : Vec P.card := D.T.M.chart D.j (D.T.M.value b) ∘ D.s

theorem Envelope.poleTuple_injective (b : D.T.M.Points) : Injective (D.poleTuple b) := by
  have he : D.poleTuple b = fun i => (D.v i).value b := funext fun i => (D.site i (D.T.M.value b)).symm
  rw [he]
  exact D.injective _

theorem Envelope.poleTuple_image (b : D.T.M.Points) : Finset.univ.image (D.poleTuple b) = (D.F.X b).P :=
  D.hp _

theorem Envelope.continuous_poleTuple : Continuous D.poleTuple := by
  have h : Continuous (D.T.M.chart D.j ∘ D.T.M.value) :=
    continuous_iff_continuousAt.mpr fun z => D.T.M.continuousAt_chart (D.hj _)
  exact continuous_pi fun i => (continuous_apply (D.s i)).comp h

theorem Envelope.poles_specialize (b : D.T.M.Points) :
    Specialization.Specializes (D.poleTuple D.b) (D.poleTuple b) :=
  specializes_proj D.s (D.specializes (D.T.M.value b))


end TubeModel
end
end ZilberPink.Coordinates
