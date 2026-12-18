import ZilberPink.ChartPrime
import ZilberPink.PlotEquations
import ZilberPink.PrimeChartLocus
import ZilberPink.ProjectiveCompact

/-!
# Recovering the subvariety from its affine prime

Near any point of the subvariety in a standard chart, the complex
zero locus of the chart prime gives exactly the subvariety.
The neighborhood excludes the missing part of the projective model.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    (j : Fin n) (Z : Subvariety X)

/-- The normalized coordinates of the subvariety in this chart. -/
def affinePiece : Set (Vec n) :=
  {w | ∃ y ∈ (Z : Set X), M.rep y j ≠ 0 ∧ M.chart j y = w}

variable (h : ∃ x ∈ (Z : Set X), M.rep x j ≠ 0)

theorem affinePiece_subset : M.affinePiece j Z ⊆ PrimeChart.locus (M.chartPrime j Z h) := by
  rintro _ ⟨y, hy, hj, rfl⟩ p hp
  exact (M.mem_chartPrime j Z h p).mp hp y hy hj

private theorem locus_mem_cone {C : Set (Vec n)} (hC : AlgebraicCone C)
    (hZ : ∀ x ∈ (Z : Set X), M.rep x ∈ C) {w : Vec n}
    (hw : w ∈ PrimeChart.locus (M.chartPrime j Z h)) : w ∈ C := by
  obtain ⟨F, he⟩ := hC.1
  rw [he]
  intro p hp
  apply hw p
  apply (M.mem_chartPrime j Z h p).mpr
  intro y hy hj
  have hm := (M.cone_chart hj hC).mp (hZ y hy)
  rw [he] at hm
  exact hm p hp

theorem eventually_affinePiece {x : X} (hj : M.rep x j ≠ 0) :
    ∀ᶠ w in 𝓝 (M.chart j x), w ∈ PrimeChart.locus (M.chartPrime j Z h) →
      w ∈ M.affinePiece j Z := by
  obtain ⟨C, D, hC, hD, hmodel⟩ := M.locallyClosed
  obtain ⟨E, hE, hAE⟩ := (M.closed_iff _).mp Z.isClosed
  have hrep (y : X) : M.rep y ∈ C \ D :=
    (hmodel _ (M.nonzero y)).mpr ⟨y, 1, one_ne_zero, (one_smul _ _).symm⟩
  have hd : M.chart j x ∈ Dᶜ := fun hd => (hrep x).2 ((M.cone_chart hj hD).mpr hd)
  filter_upwards [hD.isClosed.isOpen_compl.mem_nhds hd] with w hw hs
  have hc := M.locus_mem_cone j Z h hC (fun y _ => (hrep y).1) hs
  have he := M.locus_mem_cone j Z h hE (fun _ hy => hAE.subset hy) hs
  have hwj : w j = 1 := by
    have hh := hs (MvPolynomial.X j - 1) ((M.mem_chartPrime j Z h _).mpr
      (by intro y _ hy; simp [chart, hy]))
    simpa only [map_sub, MvPolynomial.eval_X, map_one, sub_eq_zero] using hh
  have hn : w ≠ 0 := by
    intro hz
    rw [hz, Pi.zero_apply] at hwj
    exact zero_ne_one hwj
  obtain ⟨y, a, ha, hy⟩ := (hmodel w hn).mp ⟨hc, hw⟩
  have hj' : M.rep y j ≠ 0 := by
    have hh : a * M.rep y j = 1 := (congrFun hy j).symm.trans hwj
    exact right_ne_zero_of_mul (hh.trans_ne one_ne_zero)
  have hy' : M.chart j y = w := by
    funext i
    calc
      M.chart j y i = w i / w j := by rw [hy]; exact (mul_div_mul_left _ _ ha).symm
      _ = w i := by rw [hwj, div_one]
  refine ⟨y, ?_, hj', hy'⟩
  rw [hAE]
  exact (M.cone_chart hj' hE).mpr (hy' ▸ he)

end ZilberPink.Coordinates.ProjectiveModel
