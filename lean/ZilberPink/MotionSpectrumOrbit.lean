import ZilberPink.MotionSpectrumContinuation
import ZilberPink.MotionSpectrumNear

/-!
# The entire unmarked spectrum agrees on the arithmetic orbit of the equation
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r l n : ℕ} {P D : Finset ℂ} {x : punctured P} {y : punctured D} {w : ℂ}
    {A : ℂ → Mat r} {L : Mat r} {S : Set (Path x x)}

open ArithmeticKernel FrameTuple GaugeFamily
variable {d : Fin r → ℤ} {h : ℕ} {p q : Vec (h+r*r)} {W : Slots d l → Ring h}
    {s : Fin l → Fin h} {V : Variation (model P) r}

theorem spectrumAt_countable (ha : AnalyticOnNhd ℂ A (punctured P)) (x : punctured P) :
    (spectrumAt P x.val A).Countable := by
  obtain ⟨S,hs,hg⟩ := exists_generating_loops P x
  letI := hs.fintype
  have ht : MovingTests P x S := ⟨x,id,rfl,by rwa [image_id],fun _ _ _ => rfl⟩
  rw [spectrumAt_eq_words ht ha (L:=1) (by simp)]
  exact countable_range _

variable (hp : BasedPresentation W (fun b => b ∘ s) V x p)

include hp in
theorem spectrum_orbit_of_near (hm : ∀ᶠ t in 𝓝 p, Specialization.Specializes p t →
      spectrumAt (Finset.univ.image (base h r t ∘ s)) x.val (coeff W (base h r t)) =
        spectrumAt P x.val (coeff W (base h r p))) (hx : IsAlgebraic ℚ x.val) (σ : ArithmeticAut) :
    spectrumAt (P.image σ) x.val (conjugate σ (coeff W (base h r p))) =
      spectrumAt P x.val (coeff W (base h r p)) := by
  let π := Fin.castAdd (r*r) ∘ s
  have he : Finset.univ.image (p ∘ π) = P := hp.poles
  obtain ⟨M⟩ := exists_spectrumModel (p:=p) (π:=π) hx hp.distinct (by rw [he];exact x.property)
  let B := coeff W ∘ base h r
  let K := spectrumAt P x.val (B p)
  have hK : K.Countable := spectrumAt_countable (analytic_equation hp.denominator) x
  have hB (t : M.T.M.Points) (z : ℂ) (hz : z ∉ M.sites t) : AnalyticAt ℂ (uncurry B) (M.tuple t,z) := by
    have hd := specializes_denominator (s:=s) (q:=M.tuple t) (hp.denominator.trans (congrArg polePolynomial he.symm))
      hp.distinct (M.good (M.T.M.value t)).1 (M.specializes t)
    exact analytic_coefficient hd hz
  have hh : ∀ᶠ t in 𝓝 (M.T.M.point M.b), M.values B t = K := by
    have ht : Tendsto M.tuple (𝓝 (M.T.M.point M.b)) (𝓝 p) := by
      have hz := M.continuous_tuple.tendsto (M.T.M.point M.b)
      rwa [M.tuple_at] at hz
    exact (ht.eventually hm).mono fun t ht => ht (M.specializes t)
  have ht := M.propagate hK hB hh (M.T.M.point (M.hT.act σ M.b))
  unfold SpectrumModel.values SpectrumModel.sites at ht
  rw [M.tuple_act,Function.comp_assoc,← Finset.image_image,he] at ht
  have ha : B (σ ∘ p) = conjugate σ (B p) := coeff_act σ W _
  rwa [ha] at ht

include hp in
theorem spectrum_orbit (hm : MotionAligns V x) (hx : IsAlgebraic ℚ x.val) (σ : ArithmeticAut) :
    spectrumAt (P.image σ) x.val (conjugate σ (coeff W (base h r p))) =
      spectrumAt P x.val (coeff W (base h r p)) :=
  spectrum_orbit_of_near hp (aligned_spectrum_near hp hm) hx σ

end
end ZilberPink.ScottMotion
