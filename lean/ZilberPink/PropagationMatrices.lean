import ZilberPink.PropagationConjugation

/-!
# The marked summand and nondegenerate trace pairing over the rationals
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ProjectiveModel.LineRestriction

open Energy.Characters Arithmetic DirectImage

variable {A : ModelObj} (R : A.M.LineRestriction) (x : R.curve.C.X)
    (D : FaithfulSpread A (R.curve.f x)) (E : FaithfulSpread R.curve.C x)
    {q : ℕ} (F : Family E.T.M.Points q)

namespace Transport
variable {R x D E F} (T : Transport R x D E F) {r : ℕ} (V : Variation A.M r)

def ρQ := (Int.castRingHom ℚ).mapMatrix.toMonoidHom.comp (T.ρ V)

theorem separates : TraceSeparates ((T.ρQ V).comp T.i) := by
  let U := (R.variation V).pullback R.curve.proj.regular
  have he : ⇑((T.ρQ V).comp T.i) = fun g => (U.integerPiMatrices x g).map (Int.castRingHom ℚ) := by
    funext g
    change (T.ρ V (T.i g)).map (Int.castRingHom ℚ) = _
    unfold U
    rw [T.rep_comp,Variation.integerPiMatrices_pullback]
    rfl
  rw [he]
  obtain ⟨P,hP⟩ := U.exists_integral_monodromy_matrices x
  exact (U.integral_monodromy_trace_field R.curve.C.smooth x ℚ P hP).of_span_eq
    (congrArg (Submodule.span ℚ) (U.integerPi_cast_range x ℚ P hP))

theorem mark (a : R.curve.C.M.Loops x) :
    insertAt (K := ℚ) (r := r) (R.charts.mark x) * FaithfulSpread.matrices V ℚ (R.curve.regular.loops x a) =
      T.ρQ V (T.i a) * insertAt (K := ℚ) (r := r) (R.charts.mark x) := by
  have h := R.charts.integral_mark (V.pullback R.curve.regular) x a
  rw [V.integerPiMatrices_pullback] at h
  have he := congrArg (fun B : Matrix (Fin (R.q*r)) (Fin r) ℤ => B.map (Int.castRingHom ℚ)) h
  simp only [Matrix.map_mul,insertAt_map] at he
  change _ = (T.ρ V (T.i a)).map (Int.castRingHom ℚ) * insertAt (K := ℚ) (r := r) (R.charts.mark x)
  rw [T.rep_comp]
  exact he

end Transport

end ProjectiveModel.LineRestriction

end
end ZilberPink.Coordinates
