import ZilberPink.MotionNormalizedIntegral
import ZilberPink.BoundaryFamilyPull

/-!
# Returns along a holomorphic map of punctured lines
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open BoundaryFamily ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P Q : Finset ℂ} {A B : ℂ → Mat r} {g : ℂ → ℂ}

theorem returnMatrix_pull {u : punctured P} {v : punctured Q} (γ : Path u u) (δ : Path v v)
    (hg : AnalyticOnNhd ℂ g (punctured P)) (ha : AnalyticOnNhd ℂ A (punctured Q))
    (he : EqOn B (pull g A) (punctured P)) (ht : ∀ t, g (γ t).val = (δ t).val) (M : Mat r) :
    returnMatrix B γ M = returnMatrix A δ M := by
  obtain ⟨U,hU,h₀,_⟩ := (linearTable ha).transport.continuation δ M
  have hh (t) : AnalyticAt ℂ B (γ t).val := by
    have hf := hg _ (γ t).property
    have hv := ha _ (δ t).property
    rw [←ht t] at hv
    exact (hf.deriv.fun_smul (hv.comp hf)).congr
      (((isOpen_punctured P).eventually_mem (γ t).property).mono fun _ hz => (he hz).symm)
  have h : Along (LinearAt B) γ U := by
    intro t
    obtain ⟨F,hF,hc⟩ := hU t
    rw [←ht t] at hF
    refine ⟨F ∘ g,?_,hc.mono fun k hk => ?_⟩
    · filter_upwards [(hg _ (γ t).property).continuousAt.eventually hF,
        (isOpen_punctured P).eventually_mem (γ t).property] with z hz hP
      rw [LinearAt,he hP]
      exact (hz.scomp z (hg z hP).differentiableAt.hasDerivAt).congr_deriv (smul_mul_assoc _ _ _).symm
    rwa [Function.comp_apply,ht]
  rw [returnMatrix_eq hh h h₀,returnMatrix_eq (fun t => ha _ (δ t).property) hU h₀]

theorem spectrumAt_subset_of_pull (hg : AnalyticOnNhd ℂ g (punctured P))
    (hm : MapsTo g (punctured P) (punctured Q)) (ha : AnalyticOnNhd ℂ A (punctured Q))
    (he : EqOn B (pull g A) (punctured P)) (w : ℂ) :
    spectrumAt P w B ⊆ spectrumAt Q (g w) A := by
  let f : punctured P → punctured Q := fun x => ⟨g x.val,hm x.property⟩
  have hf : Continuous f := (continuousOn_iff_continuous_restrict.mp hg.continuousOn).subtype_mk _
  rintro t ⟨v,γ,hv,hγ⟩
  refine ⟨f v,γ.map hf,congrArg g hv,?_⟩
  rw [←returnMatrix_pull γ (γ.map hf) hg ha he (fun _ => rfl),hγ]

end
end ZilberPink.ScottMotion
