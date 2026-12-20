import ZilberPink.BoundaryFamilyRankBuild

/-! A normalized arithmetic split profile needs no separate
end flag or intersection-rank hypothesis. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Coordinates PlaneVariation PathCover
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {n h r l : ℕ} {v : Vec h} {C : Specialization.Chart v n} {H : Data (Vec n) r}
  {P : Finset ℂ} {F : Vec n × ℂ → Mat r} {d : Fin r → ℤ} {V : Variation (AffineLine.model P) r}
  {x : punctured P} {R : Realization V (H.coeff 0)}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → Vec n} {s : E}

theorem SplitProfile.polar_leaf (D : SplitProfile C H P F d l) (h : Center H 0 F x R)
    (hr : H.Regular 0) (hf : AnalyticAt ℂ f s) (h₀ : f s = 0)
    (ha : ∀ᶠ y in 𝓝 s, H.Admissible V.weight V.label (form V x) F (f y)) :
    ∀ᶠ y in 𝓝 s, ∀ z, H.Polar V.weight V.label (form V x) F (f y) z := by
  obtain ⟨R',hc⟩ := h.reparam h₀
  let U := D.motion.reparam hf h₀
  have ht : Tendsto f (𝓝 s) (𝓝 0) := h₀ ▸ hf.continuousAt.tendsto
  have hA := ha.and ((ht.eventually D.fibers).mono fun _ h => h.2.2.1)
  have he (p : Pole P) : Nonempty (ArithmeticEnd C f (H.reparam f) s (U.chart p) V.label (reparam f F)) := by
    cases p with
    | none => exact D.infinite_end hf h₀ V.label
    | some i => exact D.finite_end hf h₀ V.label i
  have hF (z : ℂ) : ContinuousAt (reparam f F) (s,z) := by
    have hg : AnalyticAt ℂ (fun t : E × ℂ => (t.2,f t.1)) (s,z) :=
      analyticAt_snd.prod (hf.comp_of_eq analyticAt_fst rfl)
    have hu := (D.flag.analytic z).comp_of_eq hg (show (z,f s) = (z,0) by rw [h₀])
    have hv : reparam f F = fun t : E × ℂ => PlaneFlag.evaluate (D.filtered (f t.1)) t.2 :=
      funext fun t => D.value _ _
    rw [hv]
    exact hu.continuousAt
  exact hc.arithmetic_polar (hr.reparam hf h₀) hf h₀ (fun z _ => hF z) hA he

end
end ZilberPink.Fuchsian.BoundaryFamily
