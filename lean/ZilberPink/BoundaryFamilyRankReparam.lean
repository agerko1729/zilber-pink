import ZilberPink.BoundaryFamilyGlobal

/-! Pullback to an analytic parameterization of a monodromy level. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Filter Set Matrix Coordinates PlaneVariation PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup Y] [NormedSpace ℂ Y] {H : Data E r} {s : E} {y : Y} {f : Y → E}

def reparam (f : Y → E) (B : E × ℂ → Mat r) (p : Y × ℂ) := B (f p.1,p.2)

def Data.reparam (H : Data E r) (f : Y → E) : Data Y r :=
  ⟨H.D ∘ f,BoundaryFamily.reparam f H.A,H.x,H.L ∘ f⟩

theorem Data.Regular.reparam [CompleteSpace E] (h : H.Regular s) (hf : AnalyticAt ℂ f y) (he : f y = s) :
    (H.reparam f).Regular y := by
  subst s
  refine ⟨fun z hz => ?_,?_,h.mark.comp hf,h.det,h.mem⟩
  · have hg : ContinuousAt (fun t : Y × ℂ => (f t.1,t.2)) (y,z) :=
      (hf.continuousAt.comp continuousAt_fst).prodMk continuousAt_snd
    exact hg.eventually (h.openAt z hz)
  filter_upwards [hf.continuousAt.tendsto.eventually h.analytic,hf.eventually_analyticAt] with t ht ha z hz
  exact (ht z hz).comp_of_eq ((ha.comp_of_eq analyticAt_fst rfl).prod analyticAt_snd) rfl

variable {P : Finset ℂ} {V : Variation (AffineLine.model P) r} {R : Realization V (H.coeff s)}
  {F : E × ℂ → Mat r} {x : punctured P}

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y] in
theorem Center.reparam (h : Center H s F x R) (he : f y = s) :
    ∃ R' : Realization V ((H.reparam f).coeff y), Center (H.reparam f) y (BoundaryFamily.reparam f F) x R' := by
  subst s
  exact ⟨R,h.domain,h.base,h.initial,h.flags⟩

def Motion.reparam (U : Motion H s P) (hf : AnalyticAt ℂ f y) (he : f y = s) :
    Motion (H.reparam f) y P where
  pos i := U.pos i ∘ f
  init i := by rw [Function.comp_apply,he,U.init]
  analytic i := (U.analytic i).comp_of_eq hf he
  domain := (show Tendsto f (𝓝 y) (𝓝 s) from he ▸ hf.continuousAt.tendsto).eventually U.domain

end
end ZilberPink.Fuchsian.BoundaryFamily
