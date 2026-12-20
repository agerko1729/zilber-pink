import ZilberPink.TotalFamilyCenter
import ZilberPink.TotalFamilyOpen
import ZilberPink.TotalFamilyProfile
import ZilberPink.RealizedFamilyCriterion

/-! Transversality is closed on the analytic slice, so it
suffices to test it at points with no new arithmetic relations. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Filter Set Coordinates Matrix Infinitesimal BoundaryFamily PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
  {H : BoundaryFamily.Data E r} {s : E} {F U W : E × ℂ → Mat r} {z : ℂ} {Γ : Subgroup (RationalChange r)}

open PlaneVariation HiggsGerm
variable {P : Finset ℂ} {p : Pole P} {V : Variation (AffineLine.model P) r}
  {x : punctured P} {R : Realization V (H.coeff s)} {J : V.EndBasis (line P) p}
  {g : E → ℂ → ℂ} {T : ℂ × E → Mat r}

variable {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

def Actual (H : BoundaryFamily.Data E r) (F : E × ℂ → Mat r)
    (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (P : Finset ℂ) (s : E) :=
  H.D s = punctured P ∧ RealizedFamily.PolarizedRealization P (H.coeff s) (fun t => F (s,t)) H.x (H.L s) w a Q

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
theorem Actual.center (h : Actual H F w a Q P s) : ∃ (V : Variation (AffineLine.model P) r) (x : punctured P)
    (R : Realization V (H.coeff s)), V.weight = w ∧ V.label = a ∧ form V x = Q ∧ Center H s F x R := by
  obtain ⟨hd,hx,V,R,hw,ha,hQ,hL,hF⟩ := h
  exact ⟨V,⟨_,hx⟩,R,hw,ha,hQ,hd,rfl,hL.symm,hF⟩

theorem Actual.fiberwise (h : Actual H F w a Q P s) (hr : H.Regular s)
    (ht : Returns (H.D s) (H.coeff s) H.x (H.L s) Γ)
    (hf : ∀ z ∈ H.D s, AnalyticAt ℂ F (s,z)) (hd : ∀ z ∈ H.D s, (F (s,z)).det ≠ 0) :
    Fiberwise H F a Γ s := by
  obtain ⟨_,_,_,_,rfl,_,hc⟩ := h.center
  exact of_center hc hr ht hf hd

theorem not_horizontal_near (h : Fiberwise H F a Γ s) (hn : ¬ Horizontal H F a s) :
    ∀ᶠ y in 𝓝 s, ¬ Horizontal H F a y := by
  unfold Horizontal at hn
  push Not at hn
  obtain ⟨z,U,hU,v,hv⟩ := hn
  have hz := hU.2.self_of_nhds.2.1
  have ha := analytic_flat hU h.regular (h.analytic _ hz)
  have hd : (flat U F (s,z)).det ≠ 0 := det_flat (hU.det h.regular) (h.det _ hz)
  have ht := not_mem_near ha hd hv
  have hc : ContinuousAt (fun y : E => (y,z)) s := continuousAt_id.prodMk continuousAt_const
  have hF : ContinuousAt (fun y => ((y,z),velocity (flat U F) v (y,z))) s :=
    hc.prodMk ((analytic_velocity ha hd v).continuousAt.comp_of_eq hc rfl)
  filter_upwards [hc.eventually hU.near,hF.eventually ht] with y hy ht hh
  exact ht (hh _ _ hy v)

theorem dense_horizontal {k m : ℕ} {A : BoundaryFamily.Data (Vec k) r} {B : Vec k × ℂ → Mat r}
    {f : Vec k → Vec m} {t : Vec k} (hf : AnalyticAt ℂ f t)
    (hh : ∀ᶠ y in 𝓝 t, Fiberwise A B a Γ y)
    (ht : ∀ᶠ y in 𝓝 t, Specialization.Specializes (f y) (f t) → Horizontal A B a y) :
    ∀ᶠ y in 𝓝 t, Horizontal A B a y := by
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and (hh.and ht))
  let W := Metric.ball t R
  have ha : AnalyticOnNhd ℂ f W := fun y hy => (h hy).1
  have hd := dense_specializes Metric.isOpen_ball (convex_ball t R).isPreconnected ha ha
  filter_upwards [Metric.ball_mem_nhds t hR] with y hy
  by_contra hn
  have hv := not_horizontal_near (h hy).2.1 hn
  let q : W := ⟨y,hy⟩
  have hu : ∀ᶠ z : W in 𝓝 q, ¬ Horizontal A B a z.val := (continuous_subtype_val.tendsto q).eventually hv
  obtain ⟨z,hz,hs⟩ := mem_closure_iff_nhds.mp (hd q) _ hu
  exact hz ((h z.property).2.2 (hs t (Metric.mem_ball_self hR)).1)

end
end ZilberPink.Fuchsian.TotalFamily
