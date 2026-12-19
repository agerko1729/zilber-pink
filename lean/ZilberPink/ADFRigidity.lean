import ZilberPink.ADFRatios
import ZilberPink.ADDRigidity
import ZilberPink.ADGMatch

/-!
# Comparison of actual logarithmic disks

Ultrafilter limits of height ratios reduce to the two
orientations of the small-ratio case and the comparable
case. Nonzero peripheral logarithms exclude both former
limits. The resulting multiplier is rational.
-/

namespace ZilberPink.Coordinates.LogPair

open Filter HodgeMinors SplitLimit SplitLimit.GradedEnd
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}

theorem rigidity (V : Variation M d) (x : X) : Rigidity V x := by
  intro r s f g P P' D D' H H' hD hD' hd hd' I l t v e ht hv he
  obtain ⟨E,hE,hE'⟩ := hD.exists_gradedEnd
  obtain ⟨F,hF,hF'⟩ := hD'.exists_gradedEnd
  have h : E.Match F (l:Filter I) t v e :=
    ⟨ht,hv,V.Q x,D.A,H,D'.A,H',hE',hF',by rwa [hE,hF]⟩
  have hn : E.N ≠ 0 := hE.symm ▸ hd
  have hn' : F.N ≠ 0 := hF.symm ▸ hd'
  rcases h.ratio_cases with hr|hr|⟨b,hb,hr⟩
  · exact (hn' (h.eq_zero_of_small hr)).elim
  · exact (hn (h.symm.eq_zero_of_small hr)).elim
  obtain ⟨e₀,C,h₀,h₁⟩ := h.of_comparable hn hn' hb hr
  obtain ⟨c,hc,heq⟩ := rational_multiplier (inv_pos.mpr hb) hn'
    (show e₀.l * E.N = (↑(b⁻¹):ℂ) • (F.N * e₀.l) by rwa [Complex.ofReal_inv])
  rw [Complex.ofReal_inv] at heq
  refine ⟨e₀,c,C,hc,?_,?_⟩
  · rwa [heq,← hE,← hF]
  rwa [heq]

end ZilberPink.Coordinates.LogPair
