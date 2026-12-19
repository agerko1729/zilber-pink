import ZilberPink.AAYImage
import ZilberPink.AAYRepresentative
import ZilberPink.ABBDerivative

/-!
# Independence of the representative in the rank test

The comparison frame and its logarithm identify the derivative
with the same polynomial rows at both representatives. Their
ranks on the two prime tangents therefore agree.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r
local notation "π" => FrameTuple.base n r
local notation "b" => L.g ∘ L.q ∘ π

open scoped Matrix.Norms.Frobenius

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}

namespace Representative

variable {D} {w : ℕ → Vec (n+r*r)} (P : D.Representative I u g y z) (T : D.Representative I u g y w)
    (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))

include P T hu in
theorem close_to (i : Fin ν) : Negligible I u g (fun a => z a i - w a i) := by
  simpa only [sub_sub_sub_cancel_left] using (T.close i).sub hu (P.close i)

include P hu hy in
theorem moderate (i : Fin ν) : Moderate I u g (fun a => z a i) :=
  Sampling.moderate_of_limit hu (tendsto_pi_nhds.mp (P.limit hu hy) i)

include P T hM hu hy in
theorem close_base (i : Fin n) : Negligible I u g (fun a => M.chart L.j (b (z a)) i - M.chart L.j (b (w a)) i) := by
  apply (P.close_to T hu (Fin.castAdd (r*r) i)).congr
  filter_upwards [P.chart hM hu hy,T.chart hM hu hy] with a ha hb
  rw [ha,hb]
  rfl

include P hM hu hy in
theorem moderate_base (i : Fin n) : Moderate I u g (fun a => M.chart L.j (b (z a)) i) := by
  apply (P.moderate hu hy (Fin.castAdd (r*r) i)).congr
  exact (P.chart hM hu hy).mono fun _ h => (congrFun h i).symm

include hM hu hy in
theorem component_eq : P.B.Y =ᶠ[(I : Filter ℕ)] T.B.Y :=
  P.B.eq_of_residue T.B (D.residue_baseSamples hM hu hy P.close P.gap P.N)
    (D.residue_baseSamples hM hu hy T.close T.gap T.N) hu hM (P.moderate_base hM hu hy) (P.close_base T hM hu hy)

include hM hu hy in
theorem rank_eq :
    ∀ᶠ a in (I : Filter ℕ), Module.finrank ℂ ((PrimeChart.zariskiTangent (P.N.prime a) (z a)).map (derivativeAt D.marking (z a))) =
      Module.finrank ℂ ((PrimeChart.zariskiTangent (T.N.prime a) (w a)).map (derivativeAt D.marking (w a))) := by
  obtain ⟨K⟩ := exists_groupLog V.weight V.label
  obtain ⟨A,R,hA,_,hf⟩ := D.logarithmic_factor K hu.2
  have hz := P.limit hu hy
  have hw := T.limit hu hy
  have he := P.N.rank_derivative_eq T.N (R := R ∘ z) (R' := R ∘ w)
    (D := fderiv ℂ (D.logMark K) ∘ z) (D' := fderiv ℂ (D.logMark K) ∘ w) hu (P.moderate hu hy)
    P.gap T.gap (P.close_to T hu) hA
    (hf P.N hz (D.residue_represents hM hu hy P.close P.gap P.N))
    (hf T.N hw (D.residue_represents hM hu hy T.close T.gap T.N))
  filter_upwards [he,hz.eventually (D.logMark_rank K),hw.eventually (D.logMark_rank K)] with a he hz hw
  exact (hz _).symm.trans (he.trans (hw _))

include hM hu hy in
theorem rankBound_iff : P.RankBound ↔ T.RankBound := by
  apply eventually_congr
  filter_upwards [P.component_eq T hM hu hy,P.rank_eq T hM hu hy] with a he hr
  rw [he,hr]

end Representative

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
