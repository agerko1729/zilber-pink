import ZilberPink.ScottOrdinary
import ZilberPink.ScottGenerators
import ZilberPink.ScottArithmetic
import ZilberPink.ScottValues

/-!
# The ordinary rigidity index and the arithmetic trace orbit

The local codimension is measured in the full matrix space. The
criterion requires irreducibility of ordinary complex monodromy.
-/

namespace ZilberPink.Coordinates.AffineLine

open Set Trace RiemannCover RiemannCover.Inertia ZilberPink.Arithmetic
noncomputable section

variable {P : Finset ℂ} {x : Space P} {r : ℕ}
    (hP : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ (planePoint x).val)
    (V : Variation (model P) r)

def localCodimension (x : Space P) (b : Place) : ℕ :=
  Scott.codim (V.piMatrices ((model P).point x) (exists_model_meridian x b).choose)

include hP hx in
theorem localCodimension_eq {b : Place} (hb : b ∈ puncturePlaces P) {a : (model P).Loops x}
    (ha : Meridian b (planeLoops x a)) : localCodimension V x b = Scott.codim (V.piMatrices ((model P).point x) a) := by
  unfold localCodimension
  rw [← V.dyadicPi_codim_eta,← V.dyadicPi_codim_eta]
  exact meridian_codim_eq hP hx V hb (exists_model_meridian x b).choose_spec ha

def rigidityIndex (x : Space P) : ℤ :=
  (2 * (r*r) : ℕ) - (↑(∑ b ∈ puncturePlaces P, localCodimension V x b) : ℤ)

include hP hx in
theorem rigidityIndex_eq {n : ℕ} (A : MeridianCircuit (planePoint x) n) :
    rigidityIndex V x = (2 * (r*r) : ℕ) - (localCodimSum V A : ℤ) := by
  have he : ∑ b ∈ puncturePlaces P, localCodimension V x b = localCodimSum V A := by
    rw [← circuit_places A,Finset.sum_image A.distinct.injOn]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hp : A.place i ∈ puncturePlaces P := by
      rw [← circuit_places A]
      exact Finset.mem_image_of_mem _ hi
    rw [localCodimension_eq hP hx V hp (circuitLoop_meridian A i),V.dyadicPi_codim_eta]
  rw [rigidityIndex,he]

theorem finite_traceOrbit_of_index (hi : Scott.Irreducible (V.piMatrices ((model P).point x)))
    (hr : 0 < rigidityIndex V x) :
    (traceOrbit (galoisAction hP hx) (matrixTrace (V.dyadicPi x))).Finite := by
  obtain ⟨A⟩ := Scott.exists_meridianCircuit (planePoint x)
  rw [rigidityIndex_eq hP hx V A,sub_pos] at hr
  exact finite_traceOrbit_of_rigidity hP hx V A (V.dyadicPi_irreducible x hi) (by exact_mod_cast hr)

theorem hodgeReturns_of_index (hi : Scott.Irreducible (V.piMatrices ((model P).point x)))
    (hr : 0 < rigidityIndex V x) : HodgeReturns hP hx V :=
  (finite_traceOrbit_iff_hodgeReturns _ _ _).mp (finite_traceOrbit_of_index hP hx V hi hr)

end
end ZilberPink.Coordinates.AffineLine
