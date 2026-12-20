import ZilberPink.CuspBalanceHecke
import ZilberPink.IsogenyHeightIndex
import ZilberPink.PeriodSquareJPolynomial

/-!
# Intersections of a curve with bounded determinant correspondences

On any irreducible curve of joint domain rank two, each fixed
positive determinant contributes only finitely many points.
-/

namespace ZilberPink.Legendre.PeriodSquare

open Coordinates AffineLine CM Function Set
noncomputable section

def atDet (N : ℕ) : Set Plane := {z | Correspondence N (jInvariant (coord z.fst)) (jInvariant (coord z.snd))}

theorem closed_atDet {N : ℕ} (hN : 0 < N) : IsClosed (atDet N) := by
  obtain ⟨P,hP⟩ := exists_correspondence_equation hN
  rw [show atDet N = {z | AtInfinity.value P (jInvariant (coords z 1)) (jInvariant (coords z 0)) = 0}
    from Set.ext fun z => hP _ _]
  exact closed_j_relation P 1 0

theorem rank_atDet {N : ℕ} (hN : 0 < N) {z : Plane} (hz : z ∈ atDet N) : pair.pointOrbitRank z ≤ 1 := by
  obtain ⟨e,he⟩ := (IsogenyHeight.periodMatch_iff_correspondence
    (coord_notMem z.fst) (coord_notMem z.snd)).mpr ⟨N,hN,hz⟩
  exact Matches.pointRank_le (A:=A.charts) (B:=B.charts) (A.charts.covers z) (B.charts.covers z) he

variable {C : Subvariety Plane}

theorem finite_atDet {N : ℕ} (hN : 0 < N) (hd : sdim C ≤ 1) (ha : pair.data.a C = 2) :
    ((C : Set Plane) ∩ atDet N).Finite := by
  refine M.finite_proper_curve hd (C.isClosed.inter (closed_atDet hN)) inter_subset_left fun h => ?_
  obtain ⟨z,hz,he⟩ := (pair.domain_isGreatest C).1
  have hh := rank_atDet hN (h hz).2
  omega

theorem finite_simultaneous_of_off_match {N : ℕ} (hN : 0 < N) {F : ℂ → ℂ → Prop}
    (h : {t : ℂ × ℂ | t.1 ∈ exceptional ∧ t.2 ∈ exceptional ∧ F (jInvariant t.1) (jInvariant t.2) ∧
      ¬ Correspondence N (jInvariant t.1) (jInvariant t.2)}.Finite)
    (hF : ∀ z ∈ (C : Set Plane) ∩ simultaneous, F (jInvariant (coord z.fst)) (jInvariant (coord z.snd)))
    (hd : sdim C ≤ 1) (ha : pair.data.a C = 2) : ((C : Set Plane) ∩ simultaneous).Finite := by
  let u := fun z : Plane => (coord z.fst,coord z.snd)
  have hi : Injective u := fun x y hh => ProjectiveModel.Product.ext
    (coord_injective (congrArg Prod.fst hh)) (coord_injective (congrArg Prod.snd hh))
  refine ((h.preimage hi.injOn).union (finite_atDet hN hd ha)).subset fun z hz => ?_
  by_cases hm : z ∈ atDet N
  · exact .inr ⟨hz.1,hm⟩
  exact .inl ⟨hz.2.1,hz.2.2,hF z hz,hm⟩

end
end ZilberPink.Legendre.PeriodSquare
