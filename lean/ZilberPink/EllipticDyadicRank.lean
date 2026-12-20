import ZilberPink.EllipticDyadicUpper
import ZilberPink.GaloisMarkCharacter
import ZilberPink.TransvectionSparse
import ZilberPink.FMEquivalence

/-! Every integral variation of rank at most two over a punctured arithmetic line has finite dyadic trace orbit. -/

namespace ZilberPink.EllipticDyadic

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Coordinates AffineLine RiemannCover Arithmetic Legendre.ModularDescent

variable {P : Finset ℂ} (hp : ∀ z ∈ P, IsAlgebraic ℚ z)

include hp in
theorem elliptic {V : Variation (model P) 2} (he : V.IsElliptic)
    (hn : 0 < V.data.p (whole (Space P))) (x : punctured P) : Stable (character V x) := by
  obtain ⟨s,hs⟩ := he.2
  obtain ⟨D,_,hD⟩ := UpperCharts.exists_positive_lattice V he.1 (mark x)
  let W := D.variation (smooth P)
  have hq (i) : W.Q i = D.e.pushPairing D.Q := rfl
  let U := UpperCharts.fromOriented W he.1 s hs hq hD
  have hl : U.variation.LocalHodgeQuotient W := by
    refine ⟨he.1.symm,fun x => ⟨x,x,MTQuotient.identity 2,?_⟩⟩
    refine (W.openPatch _ _ (W.covers x)).mono fun y hy => ⟨hy,hy,fun t _ => ?_⟩
    change 1 * torusOperator 1 U.variation.label (U.variation.H x y) t =
      torusOperator 1 W.label (W.H x y) t * 1
    rw [one_mul,mul_one]
    exact torusOperator_eq_of_pieces_eq _ _ _ _ _ (U.variation.polarized x y hy).basis
      (W.polarized x y hy).basis (fun p => (UpperCharts.fromOriented_pieces W he.1 s hs hq hD hy p).symm) t
  have hv := hl.representation.period_le (smooth P) (whole (Space P))
  rw [show W.data = V.data from D.data_eq _] at hv
  obtain ⟨y,hy,hr⟩ := upper U hp (nonconstant (hn.trans_le hv))
  have hW : W.EqualLoopTraces V := by
    intro t γ
    rw [D.transportChange (smooth P) γ,RationalChange.mul_l,RationalChange.mul_l,Matrix.trace_mul_comm,
      ←mul_assoc,←RationalChange.mul_l,inv_mul_cancel]
    exact congrArg Matrix.trace (one_mul _)
  rw [←character_eq W hW x,character_eq W (W:=U.variation) (Legendre.EllipticMotion.same_loops rfl) x]
  exact stable_character_change U.variation hr hp hy x

theorem finite_traceOrbit {r : ℕ} (V : Variation (model P) r) (hr : r ≤ 2)
    {x : Space P} (hx : IsAlgebraic ℚ (planePoint x).val) :
    (traceOrbit (AffineLine.galoisAction hp hx) (matrixTrace (V.dyadicPi x))).Finite := by
  by_cases h : V.data.p (whole (Space P)) = 0
  · exact V.finite_dyadic_of_finite_monodromy (smooth P) (galoisAction_apply_continuous hp hx)
      (V.finite_monodromy_of_period_zero (smooth P) h x)
  have hn : 0 < V.data.p (whole (Space P)) := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm h)
  obtain ⟨i,j,he⟩ := V.adjacent_of_positive_period hn
  have hij : i ≠ j := by rintro rfl;omega
  have hr' : r = 2 := by omega
  subst r
  obtain ⟨n,hV⟩ := V.elliptic_shift hn
  have hs := elliptic hp hV (hn.trans_le (V.period_le_shift n _)) (planePoint x)
  have ht : Stable (character V (planePoint x)) := by
    rw [character_eq V (W:=V.tateShift n) (Legendre.EllipticMotion.same_loops rfl)]
    exact hs
  have hh := (stable_character_iff V (planePoint x) hp hx).mp ht
  have hk : mark (planePoint x) = x := coord_injective rfl
  simpa only [hk] using hh

end
end ZilberPink.EllipticDyadic
