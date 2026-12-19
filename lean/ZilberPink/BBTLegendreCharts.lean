import ZilberPink.BBTLegendreParameter
import ZilberPink.BBTLegendreTarget
import ZilberPink.BBTLegendreDescent
import ZilberPink.EmbeddingChart

/-!
# The analytic structure of the modular j-line

The inverse carries every local holomorphic germ on the quotient
to a holomorphic germ on the line, including at branch values.
-/

namespace ZilberPink.Legendre.Modular

open Coordinates UpperCharts DomainQuotient AffineLine Filter Set Function
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {D : Set Flags} (hD : D = univ)

theorem analytic_inverse {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {v : DomainQuotient level D → E} {t : ℂ} (hv : Holomorphic univ ((jLine hD).symm t) v) :
    AnalyticAt ℂ (v ∘ (jLine hD).symm) t := by
  obtain ⟨x,hx,hx',rfl⟩ := exists_jInvariant t
  let i := Patch.pick x
  have hi : x ∈ i.region := Patch.covers hx hx'
  change Holomorphic _ ((invariantEquiv hD).symm _) _ at hv
  rw [inverse_jInvariant hD i hi] at hv
  obtain ⟨F,hF,he⟩ := (holomorphic_at_project (Γ := level) (fun _ h => h.2) (locallySaturated hD) _ _ _).mp hv
  have ha : AnalyticAt ℂ jInvariant x := by
    have ht : x^2*(1-x)^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hx) (pow_ne_zero _ (sub_ne_zero.mpr hx'.symm))
    unfold jInvariant
    fun_prop
  apply ComplexGerms.analyticAt_of_comp_open_curve ha (map_nhds_jInvariant hx hx')
  apply (hF.comp_of_eq (jLift_analytic hD i hi) rfl).congr
  filter_upwards [i.isOpen.mem_nhds hi,(jLift_continuous hD i hi).eventually he] with y hy he
  change F _ = v ((invariantEquiv hD).symm (jInvariant y))
  rw [inverse_jInvariant hD i hy]
  exact he (mem_univ _)

def embed : JTarget.Points ≃ₜ DomainQuotient level D := jCoord.trans (jLine hD).symm

theorem invariant_embed (t : JTarget.Points) : invariant (embed hD t) = jCoord t :=
  (jLine hD).apply_symm_apply _

theorem analytic_extensions (t : AffineLine.Space ∅) {k : ℕ}
    (L : EmbeddingChart (embed hD (JTarget.point t)) k) :
    ∃ (g : Vec 2 → Vec k) (b : Vec k → Vec 2),
      AnalyticAt ℂ g (JTarget.chart 0 t) ∧ AnalyticAt ℂ b (L.coord (embed hD (JTarget.point t))) ∧
      ∀ᶠ u in 𝓝 (JTarget.point t), g (JTarget.chart 0 (JTarget.value u)) = L.coord (embed hD u) ∧
        b (L.coord (embed hD u)) = JTarget.chart 0 (JTarget.value u) := by
  let v := L.coord ∘ (jLine hD).symm
  have ha : AnalyticAt ℂ v (coord t) := analytic_inverse hD (L.holomorphic _ L.mem)
  obtain ⟨f,hf,he⟩ := L.factors _ L.mem univ invariant (holomorphic_invariant _)
  refine ⟨fun u => v (u 1),fun u => ![1,f u],?_,?_,?_⟩
  · have hc : AnalyticAt ℂ (fun u : Vec 2 => u 1) (JTarget.chart 0 t) :=
      analyticAt_pi_iff.mp analyticAt_id 1
    exact ha.comp_of_eq hc (by simp [JTarget])
  · apply AnalyticAt.pi
    intro i
    fin_cases i
    · exact analyticAt_const
    · exact hf
  filter_upwards [((embed hD).continuous.tendsto _).eventually he] with u hu
  have he' := (hu (mem_univ _)).trans (invariant_embed hD u)
  change v _ = _ ∧ ![1,f _] = _
  rw [he',show JTarget.chart 0 (JTarget.value u) = ![1,jCoord u] from chart_zero _]
  exact ⟨rfl,rfl⟩

end
end ZilberPink.Legendre.Modular
