import ZilberPink.CoefficientMotionTangent
import ZilberPink.GenericGraphPoint
import ZilberPink.TupleOrbits

/-!
# Arithmetic conjugates and projections of specialization charts

On a sufficiently small parameter ball the points conjugate to the
center are dense. Restricting the tuple to selected coordinates gives
a submersion to any specialization chart of the resulting tuple.
-/

namespace ZilberPink.Specialization.Chart

open Function Set Filter Coordinates
open scoped Topology
noncomputable section

variable {n m k d : ℕ} {x : Vec n}

theorem frequently_conjugate (C : Chart x k) {E : Vec k → Prop}
    (ho : ∀ᶠ t in 𝓝 0, E t → ∀ᶠ s in 𝓝 t, E s)
    (he : ∃ᶠ t in 𝓝 0, E t) :
    ∃ᶠ t in 𝓝 0, E t ∧ ∃ σ : ArithmeticAut, C.g t = σ ∘ x := by
  by_contra hn
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    ((C.analytic.eventually_analyticAt.and C.lands).and (ho.and (not_frequently.mp hn)))
  let U := Metric.ball (0 : Vec k) r
  have h₀ : (0 : Vec k) ∈ U := Metric.mem_ball_self hr
  have ha : AnalyticOnNhd ℂ C.g U := fun t ht => (h ht).1.1
  have hD := dense_specializes Metric.isOpen_ball (convex_ball _ _).isPreconnected ha ha
  obtain ⟨t,het,ht⟩ := (he.and_eventually (Metric.ball_mem_nhds _ hr)).exists
  let u : U := ⟨t,ht⟩
  have hh : ∀ᶠ v : U in 𝓝 u, E v.val :=
    (continuous_subtype_val.tendsto u).eventually ((h ht).2.1 het)
  obtain ⟨v,hv,hev⟩ := ((mem_closure_iff_frequently.mp (hD u)).and_eventually hh).exists
  have hb := (hv 0 h₀).1
  rw [C.center] at hb
  obtain ⟨σ,hσ⟩ := exists_arithmeticAut (h v.property).1.2 hb
  exact (h v.property).2.2 ⟨hev,σ,hσ.symm⟩

/-- Every tangent of the smaller tuple lifts by evaluating the same
field derivation on the full tuple. -/
theorem exists_projection (C : Chart x k) (π : Fin m → Fin n)
    {w : Vec m} (D : Chart w d) (hw : x ∘ π = w) :
    ∃ p : Vec k → Vec d, AnalyticAt ℂ p 0 ∧ p 0 = 0 ∧
      D.g ∘ p =ᶠ[𝓝 0] (fun t => C.g t ∘ π) ∧ Surjective (fderiv ℂ p 0) := by
  let L := Precision.Locus.selectMap π
  let b := L ∘ C.g
  have ha : AnalyticAt ℂ b 0 := (L.analyticAt _).comp C.analytic
  have hb : b 0 = w := (congrArg L C.center).trans hw
  let p := fun t => b t ∘ D.idx - w ∘ D.idx
  have hp : AnalyticAt ℂ p 0 :=
    (analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp ha (D.idx i)).sub analyticAt_const
  have hp₀ : p 0 = 0 := by simp only [p,hb,sub_self]
  have hlim : Tendsto b (𝓝 0) (𝓝 w) := by simpa only [hb] using ha.continuousAt.tendsto
  have he : D.g ∘ p =ᶠ[𝓝 0] b := by
    filter_upwards [C.lands,hlim.eventually D.recover] with t ht hr
    apply hr
    intro q hq
    have h := ht (MvPolynomial.rename π q)
    rw [MvPolynomial.eval₂_rename,MvPolynomial.eval₂_rename,hw] at h
    exact h hq
  refine ⟨p,hp,hp₀,he,?_⟩
  intro v
  have hv : fderiv ℂ D.g 0 v ∈ (ArithmeticDerivation.evaluate w).range := by
    rw [ArithmeticDerivation.range_evaluate,←D.tangent_range]
    exact ⟨v,rfl⟩
  obtain ⟨δ,hδ⟩ := hv
  have hu : ArithmeticDerivation.evaluate x δ ∈ (fderiv ℂ C.g 0).toLinearMap.range := by
    rw [C.tangent_range]
    exact ArithmeticDerivation.lies_in_tangent x δ
  obtain ⟨u,hu⟩ := hu
  change fderiv ℂ C.g 0 u = δ ∘ x at hu
  refine ⟨u,?_⟩
  have hdf := he.fderiv_eq (𝕜:=ℂ)
  unfold b at hdf
  rw [fderiv_comp _ (hp₀.symm ▸ D.analytic.differentiableAt) hp.differentiableAt,
    hp₀,fderiv_comp _ L.differentiableAt C.analytic.differentiableAt,L.fderiv] at hdf
  have ht := DFunLike.congr_fun hdf u
  change fderiv ℂ D.g 0 (fderiv ℂ p 0 u) = L (fderiv ℂ C.g 0 u) at ht
  rw [hu] at ht
  change fderiv ℂ D.g 0 (fderiv ℂ p 0 u) = δ ∘ (x ∘ π) at ht
  change δ ∘ w = fderiv ℂ D.g 0 v at hδ
  rw [hw,hδ] at ht
  rw [← ArithmeticDerivation.chart_projection D (fderiv ℂ p 0 u),
    ← ArithmeticDerivation.chart_projection D v,ht]

theorem exists_append_projection {w : Vec n} {h : Vec m}
    (C : Chart (Fin.append w h) k) (D : Chart w d) :
    ∃ p : Vec k → Vec d, AnalyticAt ℂ p 0 ∧ p 0 = 0 ∧
      D.g ∘ p =ᶠ[𝓝 0] (fun t => C.g t ∘ Fin.castAdd m) ∧ Surjective (fderiv ℂ p 0) :=
  C.exists_projection (Fin.castAdd m) D (funext fun i => Fin.append_left _ _ i)

end
end ZilberPink.Specialization.Chart
