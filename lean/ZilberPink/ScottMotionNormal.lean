import ZilberPink.ScottMotionResidue

/-! Normalized split equations remain normalized over the conjugate punctures. -/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation PlaneFlag Infinitesimal AffineLine PathCover
open RiemannCover.Inertia Physical ConjugateReturn LogDegree MeridianLimit
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {A : ℂ → Mat r} {d : Fin r → ℤ} {N : PolMat r}

open FilteredLine RegularSingular

theorem normalized (ha : Clears P 1 N A) (hn : Profile d (P.card-1) N)
    (hr : ∀ q : Pole P, UnitSpectrum (factor q • Physical.residues P d N q)) : NormalSplit P A d := by
  have hf : Fitted P A d := by
    intro i j
    refine ⟨N i j,fun t ht => ?_,fun h => ?_⟩
    · have he := ha t ht
      rw [pow_one] at he
      exact congrArg (fun U : Mat r => U i j) he
    have := hn i j h
    omega
  refine ⟨hf,?_,?_⟩
  · intro t ht
    choose g hg he using fun i j => (hf i j).finite ht
    let B : ℂ → Mat r := fun z i j => g i j z
    have hb : AnalyticAt ℂ B t := analytic_entries hg
    have hv : ∀ᶠ z in 𝓝[≠] t, (z-t) • A z = B z :=
      (eventually_all.mpr fun i => eventually_all.mpr (he i)).mono fun _ => Matrix.ext
    refine ⟨B,hb,?_,hv⟩
    have h := hr (some ⟨t,ht⟩)
    change UnitSpectrum ((poles (P.erase t) t)⁻¹ • evaluate N t) at h
    rwa [finite_numerator ha ht hb hv,inv_smul_smul₀ ((poles_ne_zero _ _).mpr (by simp))] at h
  choose g he hg using fun i j => (hf i j).leading
  let B : ℂ → Mat r := fun z i j => g i j z
  have hb : AnalyticAt ℂ B 0 := analytic_entries hg
  refine ⟨B,hb,?_,he⟩
  have h := hr none
  change UnitSpectrum ((-1 : ℂ) • (top d (P.card-1) N - indices d)) at h
  rw [neg_one_smul,neg_sub] at h
  rwa [infinity_numerator ha hn hb he]

theorem normal_image (h : NormalSplit P A d) (σ : ArithmeticAut) :
    NormalSplit (P.image σ) (conjugate σ A) d := by
  obtain ⟨N,ha,hn⟩ := exists_clears h.fitted
  apply normalized (clears_image σ ha) (profile_image σ hn)
  have hr (q : Pole P) : UnitSpectrum (factor (pole σ q) • Physical.residues (P.image σ) d (mapPol σ N) (pole σ q)) := by
    rw [residue_image]
    exact (unitSpectrum_factor h ha hn q).map σ
  rintro (_|⟨z,hz⟩)
  · exact hr none
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
  exact hr (some ⟨u,hu⟩)

theorem analytic_image (h : NormalSplit P A d) (σ : ArithmeticAut) :
    AnalyticOnNhd ℂ (conjugate σ A) (punctured (P.image σ)) := by
  intro z hz
  apply analytic_entries
  intro i j
  obtain ⟨q,he,_⟩ := (normal_image h σ).fitted i j
  refine ((analyticAt_id.aeval_polynomial q).fun_div (analyticAt_poles _ z)
    ((poles_ne_zero _ _).mpr hz)).congr ?_
  filter_upwards [(Finset.finite_toSet (P.image σ)).isClosed.isOpen_compl.mem_nhds hz] with t ht
  exact (div_eq_iff ((poles_ne_zero _ _).mpr ht)).mpr ((he t ht).trans (mul_comm _ _))

end
end ZilberPink.ScottMotion
