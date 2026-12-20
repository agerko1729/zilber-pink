import ZilberPink.SpinFieldThree
import ZilberPink.SpinJointRay
import ZilberPink.EALow
import ZilberPink.SpinCrossRay

/-!
# Orbit ranks and ray matchings in a common local marking
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation
variable {P : Finset ℂ} {V : Variation (model P) 3} {W : Variation (model P) 3}
    {i : Space P} {k : Space P} {A A' : ℂ → Mat 3} {C : Realization V A} {C' : Realization W A'}
    {j l : Fin 3} {s t x y : ℂ} {R : RationalChange 3}

open Infinitesimal
variable {δ : ArithmeticDerivation} {B B' : ℂ → Mat 3}

theorem rank_eq {r : ℕ} {U : Variation (model P) r} (hw : U.weight = 0) (hi : k ∈ U.patch i)
    (hp : Polarized 0 U.label (U.Q i) (U.H i k)) : Joint.rank hp = U.pointOrbitRank k := by
  rw [U.chart_orbitRank hi]
  simp only [Joint.rank,Joint.L,Variation.chartLieSpace,hw]

theorem Good.rank_one (h : Good C j) (hn : ¬ IsAlgebraic ℚ (coord i)) : V.pointOrbitRank i = 1 := by
  have ha := V.domain_one_three h.moving
  have hh := (V.domain_isGreatest (whole _)).2 ⟨i,mem_univ _,rfl⟩
  have hb : 0 ≤ V.pointOrbitRank i := Filtered.rank_nonneg _ _
  have hc : V.pointOrbitRank i ≠ 0 := mt h.algebraic hn
  omega

theorem matching_of_drop (h : Good C j) (h' : Good C' l) (hn : ¬ IsAlgebraic ℚ (coord i))
    (hd : (V.directSum W (h.weight.trans h'.weight.symm)).pointOrbitRank i <
      (V.directSum W (h.weight.trans h'.weight.symm)).data.a (whole _)) :
    ∃ R : RationalChange 3, Cross.Similarity (V.Q i) (W.Q i) R ∧
      Cross.Match (ray C j i) (ray C' l i) R.l (coord i) (coord i) := by
  let U := V.directSum W (h.weight.trans h'.weight.symm)
  have hv : Polarized 0 V.label (V.Q i) (V.H i i) := by simpa only [h.weight] using V.polarized i i (V.covers i)
  have hu : Polarized 0 W.label (W.Q i) (W.H i i) := by simpa only [h'.weight] using W.polarized i i (W.covers i)
  have hr := (rank_eq h.weight (V.covers i) hv).trans (h.rank_one hn)
  have hs := (rank_eq h'.weight (W.covers i) hu).trans (h'.rank_one hn)
  have ht : Joint.rank (hv.block hu) = U.pointOrbitRank i :=
    rank_eq (U:=U) h.weight (U.covers i) (hv.block hu)
  have he : Joint.rank (hv.block hu) = 1 := by
    have hm := (Joint.bounds hv hu).1
    have ha := V.directSum_domain_le W (h.weight.trans h'.weight.symm) (whole _)
    rw [V.domain_one_three h.moving,W.domain_one_three h'.moving] at ha
    change U.data.a (whole _) ≤ 1 + 1 at ha
    change U.pointOrbitRank i < U.data.a (whole _) at hd
    omega
  have hx := (active_transcendental h.arithmetic h.adapted h.weight h.shape h.index h.moving hn).self_of_nhds.ray
  have hy := (active_transcendental h'.arithmetic h'.adapted h'.weight h'.shape h'.index h'.moving hn).self_of_nhds.ray
  exact (Joint.rank_one_iff_ray hv hu h.shape h'.shape hr hs
    (by simpa only [line_coord] using hx.highest) hx.nonzero
    (by simpa only [line_coord] using hy.highest) hy.nonzero).mp he

end
end ZilberPink.Fuchsian.SpinSquare.PointField
