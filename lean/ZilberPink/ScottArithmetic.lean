import ZilberPink.ScottMeridian
import ZilberPink.ScottPlaces
import ZilberPink.ScottOrbit
import ZilberPink.WeilResidueArithmetic

/-!
# Arithmetic finiteness from a positive index of rigidity
-/

namespace ZilberPink.Coordinates.AffineLine

open Set Trace RiemannCover RiemannCover.Inertia ZilberPink.Arithmetic
noncomputable section

variable {P : Finset ℂ} {x : Space P} {r n : ℕ}
    (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ (planePoint x).val)
    (V : Variation (model P) r) (A : MeridianCircuit (planePoint x) n)

def localCodimSum : ℕ := ∑ i, Scott.codim (V.dyadicPi x (eta _ (circuitLoop A i)))

theorem finite_traceOrbit_of_rigidity (h : Scott.Irreducible (V.dyadicPi x))
    (hr : localCodimSum V A < 2*(r*r)) :
    (traceOrbit (galoisAction hP hx) (matrixTrace (V.dyadicPi x))).Finite := by
  classical
  let ρ := V.dyadicPi x
  let l := fun i => eta _ (circuitLoop A i)
  choose m hm he using fun i => dyadic_meridian_power V (circuitLoop_meridian A i)
  let M := ∏ i, m i
  have hM : 0 < M := Finset.prod_pos fun i _ => hm i
  have hp (i : Fin n) : (ρ (l i) ^ M - 1)^r = 0 := by
    obtain ⟨k,hk⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
    rw [show M = k * m i from hk.trans (mul_comm _ _),pow_mul]
    exact Scott.powers (he i) k
  choose e he' using fun g : RiemannCover.galoisGroup (planePoint x) => A.permutes (extension g)
  have hg (g : RiemannCover.galoisGroup (planePoint x)) (i : Fin n) :
      (ρ (galoisAction hP hx g (l i)) ^ M - 1)^r = 0 ∧
      Scott.codim (ρ (galoisAction hP hx g (l i))) ≤ Scott.codim (ρ (l (e g i))) := by
    exact meridian_power_and_codim V hP hx g (circuitLoop_meridian A i)
      (by rw [he']; exact circuitLoop_meridian A (e g i)) (hp _)
  refine (modelCircuit A).finite_orbit (eta _) (dense_eta _) (dyadic_continuous _) h
    (galoisAction hP hx) (galoisAction_apply_continuous hP hx) ?_ (fun i => ⟨M,hM,fun g => (hg g i).1⟩)
  intro g
  calc
    _ ≤ ∑ i, Scott.codim (ρ (l (e g i))) := Finset.sum_le_sum fun i _ => (hg g i).2
    _ = localCodimSum V A := Equiv.sum_comp (e g) (fun i => Scott.codim (ρ (l i)))
    _ < _ := hr

theorem hodgeReturns_of_rigidity (h : Scott.Irreducible (V.dyadicPi x))
    (hr : localCodimSum V A < 2*(r*r)) : HodgeReturns hP hx V :=
  (finite_traceOrbit_iff_hodgeReturns _ _ _).mp (finite_traceOrbit_of_rigidity hP hx V A h hr)

end
end ZilberPink.Coordinates.AffineLine
