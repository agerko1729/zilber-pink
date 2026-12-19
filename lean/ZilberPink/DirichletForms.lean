import ZilberPink.DirichletFamily

/-!
# Global scalar expressions for the variations
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Set MeasureTheory Matrix Hermitian
open scoped Topology Matrix.Norms.Frobenius

noncomputable section

variable {r : ℕ} {K : Set ℂ} {t z : ℂ} {a b : Point → ℂ}

theorem Along.add (h : Along K a t) (k : Along K b t) : Along K (a+b) t := fun z hz => (h z hz).add (k z hz)
theorem Along.sub (h : Along K a t) (k : Along K b t) : Along K (a-b) t := fun z hz => (h z hz).sub (k z hz)
theorem Along.scale (h : Along K a t) (c : ℂ) : Along K (c • a) t := fun z hz => (h z hz).scale c

theorem W_W_congr (he : a =ᶠ[𝓝 (t,z)] b) (v w : Point × Point) :
    W v (W w a) (t,z) = W v (W w b) (t,z) :=
  W_congr _ ((eventually_eventually_nhds.mpr he).mono fun _ hh => W_congr w hh)

namespace Family

variable (P : Family r K t)

def first := W T P.value - W Z P.A

def second := mixed T P.value - (2:ℂ) • W (bar Z) P.C - W Z (W (bar T) P.A) + W (bar Z) (W (bar T) P.B)

theorem first_smooth : Along K P.first t := (P.value_smooth.W T).sub (P.A_smooth.W Z)

theorem second_smooth : Along K P.second t :=
  ((((P.value_smooth.W T).W (bar T)).sub ((P.C_smooth.W _).scale _)).sub
    ((P.A_smooth.W _).W _)).add ((P.B_smooth.W _).W _)

theorem first_eq (hz : z ∈ interior K) : P.first (t,z) =
    trPair (speed (P.H z) Z (t,z)) (shear (P.H z) P.μ T Z (t,z)) := by
  have hb := interior_subset hz
  rw [first,Pi.sub_apply,W_congr _ (P.value_eq hb),W_congr _ (P.A_eq hb),
    W_density_shear (P.metric z hb) (P.beltrami z hb) (P.harmonic z hz),add_sub_cancel_left]

theorem first_hopf (hz : z ∈ interior K) :
    P.first (t,z) - W (bar Z) P.B (t,z) = -(W T P.μ (t,z) * hopf (P.H z) Z (t,z)) := by
  have hb := interior_subset hz
  rw [first,Pi.sub_apply,W_congr _ (P.value_eq hb),W_congr _ (P.A_eq hb),W_congr _ (P.B_eq hb),
    W_density (P.metric z hb) (P.beltrami z hb) (P.harmonic z hz)]
  ring

theorem second_eq (hz : z ∈ interior K) : P.second (t,z) =
    2 * trPair (shearBar (P.H z) P.μ T Z (t,z)) (shear (P.H z) P.μ T Z (t,z)) +
      ric (P.H z) T Z (t,z) / 2 := by
  have hb := interior_subset hz
  simp only [second,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mixed_congr (P.value_eq hb),
    W_congr _ (P.C_eq hb),W_W_congr (P.A_eq hb),W_W_congr (P.B_eq hb)]
  rw [mixed_density (P.metric z hb) (P.beltrami z hb) (P.harmonic z hz)]
  ring

theorem estimate (hz : z ∈ interior K) (c : ℂ) :
    4 * (star c * P.first (t,z)).re ≤ (P.second (t,z)).re + 2 * ‖c‖^2 * (P.value (t,z)).re := by
  have hb := interior_subset hz
  simp only [first,second,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mixed_congr (P.value_eq hb),
    W_congr _ (P.value_eq hb),W_congr _ (P.A_eq hb),W_congr _ (P.C_eq hb),W_W_congr (P.A_eq hb),
    W_W_congr (P.B_eq hb)]
  exact density_estimate (P.metric z hb) (P.beltrami z hb) (P.harmonic z hz) c

end Family

end
end ZilberPink.Energy.Dirichlet
