import ZilberPink.PlaneConjugateScale
import ZilberPink.GaugeLineMeromorphic
import ZilberPink.ACXRealization

/-! Arithmetic conjugation preserves logarithmic ends in any logarithmic realization of a variation. -/

namespace ZilberPink.Fuchsian

open Coordinates PlaneVariation Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A B F G : ℂ → Mat r}

theorem LogarithmicEnds.of_gauge (h : LogarithmicEnds P A) (hf : Regular P F) (hg : Regular P G)
    (hi : ∀ t ∉ P, G t * F t = 1) (hd : Horizontal P B A G) : LogarithmicEnds P B := by
  constructor
  · intro p hp
    exact (h.finite p hp).transfer (hf.mero p) (hg.mero p)
      ((eventually_off P p).mono fun z hz => hi z hz) ((eventually_off P p).mono fun z hz => hd z hz)
  refine h.infinite.transfer hf.mero_infinity hg.mero_infinity
    ((eventually_off_inv P).mono fun _ hz => hi _ hz) ?_
  filter_upwards [eventually_off_inv P,self_mem_nhdsWithin] with z hz hn
  have hh := (hd _ hz).scomp z (hasDerivAt_inv hn)
  simpa only [Function.comp_def,atInfinity,smul_sub,smul_mul_assoc,mul_smul_comm] using hh

theorem Horizontal.conjugated (h : Horizontal P A B G) (hg : Regular P G)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut) :
    Horizontal P (conjugate σ A) (conjugate σ B) (conjugate σ G) := by
  intro t ht
  obtain ⟨z,rfl⟩ := σ.surjective t
  have hz : z ∉ P := by simpa using off_arithmetic hp σ.symm ht
  simp only [conjugate_apply,← map_mul,← map_sub]
  exact hg.conjugate_deriv hp σ hz (h z hz)

open AffineLine

variable {V : Variation (model P) r}

private theorem filtered_identity (V : Variation (model P) r) :
    V.RationalFiltered V (fun _ => LinearEquiv.refl ℂ (Vec r)) := by
  have h (i j : Fin r) : ∃ q : ℚ, (q:ℂ) = (Pi.single j (1:ℂ) : Vec r) i := by
    exact ⟨if i = j then 1 else 0,by rw [Pi.single_apply]; split_ifs <;> simp⟩
  exact ⟨fun _ => h,fun _ => h,fun x => (V.openPatch _ _ (V.covers x)).mono fun _ ht => ⟨ht,ht,fun _ => rfl⟩,
    fun _ _ => Set.image_id _,fun _ _ => Set.image_id _⟩

theorem Realization.conjugate_logarithmicEnds (C : Realization V A) (ha : LogarithmicEnds P A)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut) : LogarithmicEnds P (conjugate σ A) := by
  obtain ⟨D⟩ := (V.planeAtlas (line_curve P)).exists_splitting
  let E : Global V (line_curve P) := D.frame
  let J := fun _ : Space P => LinearEquiv.refl ℂ (Vec r)
  have hJ : V.RationalFiltered V J := filtered_identity V
  have he := ((E.presentation D.regular D.invertible).some.fitted.conjugate hp σ).logarithmicEnds
  obtain ⟨hf,hg⟩ := E.realization.regular_gauges C J E.logarithmicEnds ha hJ
  refine he.of_gauge (hf.conjugated hp σ) (hg.conjugated hp σ) (fun t ht => ?_)
    ((E.realization.gauge_horizontal_inverse C J hJ).conjugated hg hp σ)
  have hr := E.realization.gauge_inverse C J (of (σ.symm t) (off_arithmetic hp σ.symm ht))
  change C.gauge E.realization (fun x => (J x).symm) (σ.symm t) * E.realization.gauge C J (σ.symm t) = 1 at hr
  simp only [conjugate,← map_mul,hr,map_one]

end
end ZilberPink.Fuchsian
