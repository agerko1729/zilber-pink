import ZilberPink.PlaneVariationEnd
import ZilberPink.PlaneBundle
import ZilberPink.AffineLine

/-! The logarithmic extension of the flat bundle of a horizontal variation on a punctured sphere. -/

namespace ZilberPink.Coordinates

open Filter Matrix PlaneVariation
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

namespace PlaneVariation

def line (P : Finset ℂ) (t : ℂ) : AffineLine.Space P := AffineLine.plot P (fun _ => t)

theorem coord_line {P : Finset ℂ} {t : ℂ} (ht : t ∉ P) : AffineLine.coord (line P t) = t :=
  AffineLine.coord_plot ht

@[simp] theorem line_coord {P : Finset ℂ} (x : AffineLine.Space P) : line P (AffineLine.coord x) = x :=
  AffineLine.coord_injective (coord_line (AffineLine.coord_notMem _))

theorem line_curve (P : Finset ℂ) : Curve (AffineLine.model P) P (line P) := by
  intro z hz
  refine ⟨0,Eventually.of_forall fun _ => by simp,?_⟩
  have h : AnalyticAt ℂ (fun t : ℂ => ![(1:ℂ),t]) z := by
    apply analyticAt_pi_iff.mpr
    intro i
    fin_cases i
    · exact analyticAt_const
    exact analyticAt_id
  refine h.congr ?_
  filter_upwards [P.finite_toSet.isClosed.isOpen_compl.eventually_mem hz] with t ht
  rw [Function.comp_apply,AffineLine.chart_zero,coord_line ht]

end PlaneVariation

namespace Variation

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} (V : Variation M d)
    {P : Finset ℂ} {f : ℂ → X} (hf : Curve M P f)

def logChart (P : Finset ℂ) (f : ℂ → X) : X ⊕ Pole P → Set ℂ
  | .inl i => V.nativeChart P f i
  | .inr q => q.region

def logBasis (hf : Curve M P f) : X ⊕ Pole P → ℂ → Mat d
  | .inl i => V.nativeBasis f i
  | .inr q => (V.endBasis hf q).B

include hf in
theorem logChart_open (i : X ⊕ Pole P) : IsOpen (V.logChart P f i) := by
  cases i with
  | inl i => exact V.nativeChart_open hf i
  | inr q => exact q.opened

theorem logBasis_det {i : X ⊕ Pole P} {z : ℂ} (hi : z ∈ V.logChart P f i) :
    (V.logBasis hf i z).det ≠ 0 := by
  cases i with
  | inl i => exact V.nativeBasis_det hi
  | inr q => exact (V.endBasis hf q).det z

theorem logBasis_analytic {i : X ⊕ Pole P} {z : ℂ} (hi : z ∈ V.logChart P f i) (hz : z ∉ P) :
    AnalyticAt ℂ (V.localBasis f (V.logBasis hf i) z) z := by
  cases i with
  | inl i => exact analyticAt_const.congr (V.nativeBasis_flat hf hi).symm
  | inr q => exact ((V.endBasis hf q).connection hi hz).1

theorem logChart_only {i : X ⊕ Pole P} {z : ℂ} (hi : z ∈ V.logChart P f i) (hz : z ∈ P) :
    i = .inr (some ⟨z,hz⟩) := by
  cases i with
  | inl i => exact (hi.1 hz).elim
  | inr q => exact congrArg Sum.inr (q.only_center hi hz)

def planeAtlas (hf : Curve M P f) : PlaneBundle.Atlas d where
  ι := X ⊕ Pole P
  U := V.logChart P f
  opened := V.logChart_open hf
  covers z := by
    by_cases hz : z ∈ P
    · exact ⟨.inr (some ⟨z,hz⟩),Pole.center hz⟩
    exact ⟨.inl (f z),hz,V.covers _⟩
  B := V.logBasis hf
  basis _ _ hi := V.logBasis_det hf hi
  transition i j z hi hj := by
    by_cases hz : z ∈ P
    · have he : j = i := (V.logChart_only hj hz).trans (V.logChart_only hi hz).symm
      subst j
      apply (analyticAt_const (v := (1 : Mat d))).congr
      filter_upwards [(V.logChart_open hf i).eventually_mem hi] with t ht
      exact (nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (V.logBasis_det hf ht))).symm
    exact V.analytic_transition_of_localBasis hf hz (V.logBasis_det hf hi)
      (V.logBasis_analytic hf hi hz) (V.logBasis_analytic hf hj hz)
  last := .inr none
  exterior := Pole.exterior P

def lineAtlas (W : Variation (AffineLine.model P) d) : PlaneBundle.Atlas d :=
  W.planeAtlas (line_curve P)

end Variation
end
end ZilberPink.Coordinates
