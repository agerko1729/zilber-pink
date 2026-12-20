import ZilberPink.BoundaryPositivityEnd
import ZilberPink.BoundaryPositivityDecay

/-! A common punctured neighborhood works for all nearby parameters in
the intersection-rank stratum and for all branches of the logarithm. -/

namespace ZilberPink.Coordinates.BoundaryPositivity

open Matrix Filter Set WeightEstimate HodgeMinors
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {y₀ : E} {F : ℂ × E → Mat r}

theorem analytic_end (P : LogPencil w a Q) (D : Chains P.N)
    (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix P.N = P.N) (ha : AnalyticAt ℂ F (0,y₀))
    (h₀ : (F (0,y₀)).det ≠ 0) (hf : ∀ p, step a (F (0,y₀)) p = step a (P.A 0) p) :
    ∀ᶠ t in 𝓝 (0,y₀), RanksLE D a (F (0,y₀)) (F (0,t.2)) → Isotropic w a Q (F t) →
      ∀ z, disk z = t.1 → phase P.N z * F t ∈ polarizedFrames w a Q := by
  let S := {t : ℂ × E | RanksLE D a (F (0,y₀)) (F (0,t.2))}
  let g := fun t : S => (disk t.val.1,t.val.2)
  let l := comap g (𝓝 (0,y₀))
  have h : Tendsto g l (𝓝 (0,y₀)) := tendsto_comap
  have hy := (continuous_snd.tendsto ((0:ℂ),y₀)).comp h
  change Tendsto (fun t : S => t.val.2) l (𝓝 y₀) at hy
  have ht := (continuous_fst.tendsto ((0:ℂ),y₀)).comp h
  have hz := height_infty (z:=fun t : S => t.val.1) ht
  have hb : Tendsto (fun t : S => F (0,t.val.2)) l (𝓝 (F (0,y₀))) :=
    ha.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds hy)
  have he := pencil_eventually P D hr h₀ hf hb hz (analytic_rapid ha hy hz)
    (Eventually.of_forall fun t : S => t.property)
  obtain ⟨U,hU,h⟩ := mem_comap.mp he
  filter_upwards [hU] with t ht hk hi z hz
  let u : S := ⟨(z,t.2),hk⟩
  have hu : g u = t := Prod.ext hz rfl
  have hh := h (show u ∈ g ⁻¹' U by change g u ∈ U;rwa [hu])
  change Isotropic w a Q (F (g u)) → phase P.N z * F (g u) ∈ polarizedFrames w a Q at hh
  rwa [hu,imp_iff_right hi] at hh

theorem analytic_radius (P : LogPencil w a Q) (D : Chains P.N)
    (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix P.N = P.N) (ha : AnalyticAt ℂ F (0,y₀))
    (h₀ : (F (0,y₀)).det ≠ 0) (hf : ∀ p, step a (F (0,y₀)) p = step a (P.A 0) p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ y in 𝓝 y₀, RanksLE D a (F (0,y₀)) (F (0,y)) →
      ∀ z, ‖disk z‖ < ε → Isotropic w a Q (F (disk z,y)) →
        phase P.N z * F (disk z,y) ∈ polarizedFrames w a Q := by
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp (analytic_end P D hr ha h₀ hf)
  obtain ⟨ε,he,hb⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨ε,he,?_⟩
  filter_upwards [hV] with y hy hd z hz hi
  exact h (show (disk z,y) ∈ U ×ˢ V from ⟨hb (mem_ball_zero_iff.mpr hz),hy⟩) hd hi z rfl

theorem logDisk_radius {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {p : ℂ} {R : ℝ} {f : ℂ → X} {x : X} {T : RationalChange r}
    {A : V.LogDisk p R f x T} {H : ℂ → Mat r} (h : A.Lift H) (D : Chains A.N)
    (ha : AnalyticAt ℂ F (0,y₀)) (h₀ : (F (0,y₀)).det ≠ 0)
    (hf : ∀ p, step V.label (F (0,y₀)) p = step V.label (A.A 0) p) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ y in 𝓝 y₀, RanksLE D V.label (F (0,y₀)) (F (0,y)) →
      ∀ z, ‖disk z‖ < ε → Isotropic V.weight V.label (V.Q x) (F (disk z,y)) →
        phase A.N z * F (disk z,y) ∈ polarizedFrames V.weight V.label (V.Q x) := by
  let P : LogPencil V.weight V.label (V.Q x) := ⟨A.N,A.nilp,A.A,A.analytic,A.det,H,h.shift,h.branches⟩
  exact analytic_radius P D A.rational ha h₀ hf

end
end ZilberPink.Coordinates.BoundaryPositivity
