import ZilberPink.RealizedFamilyFrame
import ZilberPink.ACLFlag
import ZilberPink.IntegralFlags

/-!
# Local integral markings of a single-valued polarized differential system
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace RealizedFamily

open PathCover AffineLine Infinitesimal BoundaryFamily Matrix
variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {L : Mat r} {x : punctured P}
    {Γ : Subgroup (RationalChange r)} {Q : Matrix (Fin r) (Fin r) ℚ}
    {a : Fin r → ℤ} {w : ℤ} {B : ℂ → Mat r}

/-- Positivity tests an actual analytic continuation from the
marked point. It includes the opposedness of the Hodge filtration. -/
structure PositiveSystem (A B : ℂ → Mat r) (x : punctured P) (L : Mat r)
    (Γ : Subgroup (RationalChange r)) (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) : Prop where
  analytic : AnalyticOnNhd ℂ A (punctured P)
  flag : AnalyticOnNhd ℂ B (punctured P)
  unit : ∀ z ∉ P, (B z).det ≠ 0
  drop : ∀ z ∉ P, ∀ i j, a i < a j - 1 → ((B z)⁻¹ * (deriv B z - A z * B z)) i j = 0
  initial : L.det ≠ 0
  returns : Returns (punctured P) A x.val L Γ
  integral : ∀ e ∈ Γ, e.integral
  isometry : Γ ≤ PeriodSymmetry.isometries Q
  polar : ∀ z M, Reach (punctured P) A x.val L z M → M⁻¹ * B z ∈ polarizedFrames w a Q

theorem near_coord {x : Space P} {Q : ℂ → Prop} (h : ∀ᶠ z in 𝓝 (coord x), Q z) :
    (model P).Near x (fun y => Q (coord y)) := by
  refine ⟨0,by simp,{v | Q (v 1)},?_,fun _ _ ht => by simpa using ht⟩
  rw [chart_zero]
  exact (continuous_apply (1 : Fin 2)).continuousAt.eventually h

namespace PositiveSystem

variable (H : PositiveSystem A B x L Γ w a Q) (i j : Space P) {y : Space P}

def localFrame := (exists_localFrame H.analytic x L ⟨coord i,coord_notMem i⟩).some

def frame := (H.localFrame i).frame

def patch : Set (Space P) := coord ⁻¹' (H.localFrame i).U

theorem covers : i ∈ H.patch i := (H.localFrame i).center

theorem openPatch (h : y ∈ H.patch i) : (model P).Near y (fun z => z ∈ H.patch i) :=
  near_coord ((H.localFrame i).isOpen.eventually_mem h)

theorem det (h : y ∈ H.patch i) : (H.frame i (coord y)).det ≠ 0 :=
  Reach.det H.analytic H.initial ((H.localFrame i).reaches _ h)

def initials (z : ℂ) := (H.frame i z)⁻¹ * B z

theorem flags (h : y ∈ H.patch i) : H.initials i (coord y) ∈ polarizedFrames w a Q :=
  H.polar _ _ ((H.localFrame i).reaches _ h)

def comparison (z : ℂ) := (H.frame i z)⁻¹ * H.frame j z

theorem comparison_mem (hi : y ∈ H.patch i) (hj : y ∈ H.patch j) :
    ∃ e ∈ Γ, H.comparison i j (coord y) = e.l := by
  obtain ⟨e,he,h⟩ := H.returns.change H.analytic ((H.localFrame i).reaches _ hi) ((H.localFrame j).reaches _ hj)
  change H.frame j _ = H.frame i _ * e.l at h
  exact ⟨e,he,by rw [comparison,h,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (H.det i hi))]⟩

end PositiveSystem

end RealizedFamily
end
end ZilberPink.Fuchsian
