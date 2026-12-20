import ZilberPink.SpinFieldRank
import ZilberPink.SpinFieldPersist
import ZilberPink.SmoothMarkedDescent

/-!
# A strict drop of joint rank on the diagonal forces an algebraic parameter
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

theorem algebraic_sum (h : Good C j) (h' : Good C' l)
    (hd : (V.directSum W (h.weight.trans h'.weight.symm)).pointOrbitRank i <
      (V.directSum W (h.weight.trans h'.weight.symm)).data.a (whole _)) :
    IsAlgebraic ℚ (coord i) := by
  by_contra hn
  let U := V.directSum W (h.weight.trans h'.weight.symm)
  obtain ⟨R,hR,he⟩ := matching_of_drop h h' hn hd
  have hx := active_transcendental h.arithmetic h.adapted h.weight h.shape h.index h.moving hn
  have hy := active_transcendental h'.arithmetic h'.adapted h'.weight h'.shape h'.index h'.moving hn
  have hh := near_coord ((hx.and hy).and (match_near h h' hn hR he))
  have eq : (model P).Near i (fun k => U.pointOrbitRank k = V.pointOrbitRank k) := by
    refine (hh.and (U.openPatch i i (U.covers i))).mono ?_
    rintro k ⟨⟨⟨a,b⟩,c,hc⟩,hk⟩
    have hv : Polarized 0 V.label (V.Q i) (V.H i k) := by simpa only [h.weight] using V.polarized i k hk.1
    have hu : Polarized 0 W.label (W.Q i) (W.H i k) := by simpa only [h'.weight] using W.polarized i k hk.2
    have hw : ray C' l i (coord k) ∈ piece W.label (W.H i k) 1 := by
      simpa only [line_coord] using b.ray.highest
    refine (rank_eq (U:=U) h.weight hk (hv.block hu)).symm.trans ?_
    refine (Joint.rank_of_ray hv hu h.shape h'.shape hR a.ray.nonzero
      (by simpa only [line_coord] using a.ray.highest) ?_).trans (rank_eq h.weight hk.1 hv)
    exact hc.symm ▸ FiniteMonodromy.columns_smul hw c
  obtain ⟨k,_,_,hk,_,_,hm,_⟩ := U.exists_max_group_near_smooth (smooth P) (L:=whole _) (mem_univ i) (U.covers i) eq
  have ha := V.domain_one_three h.moving
  have hb := (V.domain_isGreatest (whole _)).2 ⟨k,mem_univ _,rfl⟩
  have hr := h.rank_one hn
  change U.pointOrbitRank i < U.data.a (whole _) at hd
  rw [eq.self,hr,←hm,hk] at hd
  omega

end
end ZilberPink.Fuchsian.SpinSquare.PointField
