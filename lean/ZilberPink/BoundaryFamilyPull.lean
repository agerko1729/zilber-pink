import ZilberPink.BoundaryFamilyTransport

/-! Analytic change of the space variable in a continuation problem.
This covers a moving finite end, infinity, and a power substitution. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Infinitesimal Coordinates
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {r : ℕ} {D D' : Set ℂ} {g : ℂ → ℂ} {A : ℂ → Mat r} {M N : Mat r} {x y : ℂ}

def pull (g : ℂ → ℂ) (A : ℂ → Mat r) (z : ℂ) := deriv g z • A (g z)

theorem analytic_pull (hh : AnalyticOnNhd ℂ g D) (hg : MapsTo g D D') (ha : AnalyticOnNhd ℂ A D') :
    AnalyticOnNhd ℂ (pull g A) D :=
  fun z hz => (hh z hz).deriv.fun_smul ((ha _ (hg hz)).comp (hh z hz))

theorem Reach.pull (hh : AnalyticOnNhd ℂ g D) (hg : MapsTo g D D') (ha : AnalyticOnNhd ℂ A D')
    (h : Reach D (pull g A) x M y N) : Reach D' A (g x) M (g y) N := by
  obtain ⟨hx,hy,γ,f,hf,h₀,h₁⟩ := h
  let G : D → D' := fun t => ⟨g t.val,hg t.property⟩
  have hc : Continuous G := (continuousOn_iff_continuous_restrict.mp hh.continuousOn).subtype_mk _
  let δ := γ.map hc
  obtain ⟨u,hu,hu₀,_⟩ := (linearTable ha).transport.continuation δ M
  have hk : Along (LinearAt (BoundaryFamily.pull g A)) γ u := by
    intro t
    obtain ⟨F,hF,he⟩ := hu t
    refine ⟨F ∘ g,?_,he⟩
    have hz := hh _ (γ t).property
    filter_upwards [hz.eventually_analyticAt,hz.continuousAt.eventually hF] with v hv h'
    exact (h'.scomp v hv.differentiableAt.hasDerivAt).congr_deriv (smul_mul_assoc _ _ _).symm
  have he := (linearTable (analytic_pull hh hg ha)).eq_of_same hk hf (hu₀.trans h₀.symm)
  exact ⟨hg hx,hg hy,δ,u,hu,hu₀,(congrFun he 1).trans h₁⟩

theorem Returns.pull {Γ : Subgroup (RationalChange r)} (h : Returns D' A (g x) M Γ)
    (hh : AnalyticOnNhd ℂ g D) (hg : MapsTo g D D') (ha : AnalyticOnNhd ℂ A D') :
    Returns D (BoundaryFamily.pull g A) x M Γ :=
  fun _ hu => h _ (hu.pull hh hg ha)

theorem Reach.compare {B G : ℂ → Mat r} (ho : IsOpen D) (hg : ∀ z ∈ D, DiskFlow.Between A B G z)
    (h : Reach D A x M y N) : Reach D B x (G x*M) y (G y*N) := by
  obtain ⟨hx,hy,γ,f,hf,h₀,h₁⟩ := h
  refine ⟨hx,hy,γ,fun t => G (γ t).val * f t,?_,by simp [h₀],by simp [h₁]⟩
  intro t
  obtain ⟨F,hF,he⟩ := hf t
  refine ⟨fun z => G z * F z,?_,he.mono fun s hs => congrArg (G (γ s).val * ·) hs⟩
  filter_upwards [ho.eventually_mem (γ t).property,hF] with v hv h'
  exact ((hg v hv).fun_mul h').congr_deriv (by simp [sub_mul,mul_assoc])

end
end ZilberPink.Fuchsian.BoundaryFamily
