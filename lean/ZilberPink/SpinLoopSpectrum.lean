import ZilberPink.SpinLoopPowers
import ZilberPink.EllipticMotionConclusion
import ZilberPink.SpectrumPullPowers

/-! Ordinary algebraic trace spectra of ternary systems linked to elliptic systems by a moving algebraic branch. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open PathCover ScottMotion AffineLine ConjugateReturn
variable {P Q : Finset ℂ} {A : ℂ → Mat 3} {B : ℂ → Mat 2}

theorem Branch.transfer_spectrum (h : Branch P Q A B)
    (ha : AnalyticOnNhd ℂ A (punctured P)) (hb : AnalyticOnNhd ℂ B (punctured Q))
    (hd : Determinants P A) (he : Determinants Q B)
    (hs : ∀ y : punctured Q, spectrumAt Q y.val B ⊆ {t | IsAlgebraic ℚ t}) (v : punctured P) :
    spectrumAt P v.val A ⊆ {t | IsAlgebraic ℚ t} := by
  obtain ⟨x,y,hu,hv,n,hn,hpow⟩ := h.paired_powers ha hb hd he
  let U := returnRep ha x hu
  let V := returnRep hb y hv
  have hp (g : FundamentalGroup (punctured P) x) : IsAlgebraic ℚ (U (g^n)).trace := by
    obtain ⟨w,c,hc,hm⟩ := hpow g
    have hh : (V w).det^2 = 1 := by
      obtain ⟨δ,hδ⟩ := Path.Homotopic.Quotient.mk_surjective w.toPath
      change FundamentalGroup.fromPath (.mk δ) = w at hδ
      rw [←hδ,show V = returnRep hb y hv from rfl,returnRep_loop]
      exact he y δ _ hv
    have hj : IsAlgebraic ℚ (V w).trace := by
      apply hs y
      rw [spectrumAt_eq_range y hb hv]
      exact mem_range_self w
    exact algebraic_trace hc hm hh hj
  rw [spectrumAt_change ha v x,spectrumAt_eq_range x ha hu]
  rintro _ ⟨g,rfl⟩
  change IsAlgebraic ℚ (U g).trace
  apply AdjointMotion.algebraic_trace_of_power_moments hn
  intro i
  rw [AdjointMotion.moments,←pow_mul,Nat.mul_comm,pow_mul,←map_pow,←map_pow]
  exact hp _

theorem determinants_conjugate {r : ℕ} {V : Variation (model P) r} {A : ℂ → Mat r}
    (R : Realization V A) (hA : LogarithmicEnds P A) (σ : ArithmeticAut) :
    Determinants (P.image σ) (conjugate σ A) := by
  intro x γ M hM
  have he : σ.symm x.val ∉ P := fun h => x.property (Finset.mem_image.mpr ⟨_,h,σ.apply_symm_apply _⟩)
  exact EllipticMotion.det_square R hA he Subset.rfl (σ.apply_symm_apply _) hM γ

theorem Branch.algebraic_spectrum {V : Variation (model P) 3} {W : Variation (model Q) 2} {σ : ArithmeticAut}
    (h : Branch (P.image σ) (Q.image σ) (conjugate σ A) (conjugate σ B))
    (R : Realization V A) (hA : LogarithmicEnds P A)
    (S : Realization W B) (hB : LogarithmicEnds Q B) (y : punctured (P.image σ)) :
    spectrumAt (P.image σ) y.val (conjugate σ A) ⊆ {u : ℂ | IsAlgebraic ℚ u} := by
  refine h.transfer_spectrum (EllipticMotion.analytic_conjugates (R.regular_of_logarithmicEnds hA) σ)
    (EllipticMotion.analytic_conjugates (S.regular_of_logarithmicEnds hB) σ)
    (determinants_conjugate R hA σ) (determinants_conjugate S hB σ) ?_ y
  intro v t ht
  obtain ⟨i,rfl⟩ := EllipticMotion.integral_spectra S hB le_rfl σ v ht
  simpa using (isAlgebraic_algebraMap (A:=ℂ) (i:ℚ))

end
end ZilberPink.Fuchsian.SpinSquare
