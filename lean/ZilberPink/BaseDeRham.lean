import ZilberPink.RegularMarking

/-!
# Pulling back de Rham data from a base chart

Express the connection in the differentials of the base coordinates.
After restriction to a regular chart of a tuple, the derivatives of
the projected base coordinates are regular too. The chain rule gives
the horizontal equation in the parameters of this chart.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {n s r m d : ℕ}

namespace RegularOverAlgebraics

variable {w : Vec s → Vec n} {f : Vec s → ℂ}

theorem recenter (hf : RegularOverAlgebraics w f) :
    ∀ᶠ v in 𝓝 (0 : Vec s), RegularOverAlgebraics (fun t => w (v + t)) (fun t => f (v + t)) := by
  obtain ⟨a, b, h⟩ := hf
  filter_upwards [h.eventually_nhds] with v hv
  have ht : Tendsto (fun t : Vec s => v + t) (𝓝 0) (𝓝 v) := by
    simpa only [add_zero] using (continuous_const_add v).tendsto (0 : Vec s)
  exact ⟨a, b, ht.eventually hv⟩

/-- Composition preserves regularity when the projected coordinates
are themselves regular germs in the new chart. -/
theorem pullback {g : Vec d → Vec m} {p : Vec d → Vec s}
    (hf : RegularOverAlgebraics w f) (hg : ContinuousAt g 0)
    (hp : Tendsto p (𝓝 0) (𝓝 0)) (hw : ∀ i, RegularOverAlgebraics g (fun t => w (p t) i)) :
    RegularOverAlgebraics g (f ∘ p) := by
  obtain ⟨a, b, h⟩ := hf
  have he := hp.eventually h
  have ha := eval_regular (x := w ∘ p) hw a
  have hb := eval_regular (x := w ∘ p) hw b
  apply (ha.mul (hb.inv hg he.self_of_nhds.1)).congr
  filter_upwards [he] with t ht
  exact (div_eq_mul_inv _ _).symm.trans ht.2.symm

end RegularOverAlgebraics

theorem derivativeAt_shift (c : Vec s → Mat r) (v t : Vec s) :
    derivativeAt (fun a => c (v + a)) t = derivativeAt c (v + t) := by
  apply LinearMap.ext
  intro u
  ext i j
  exact DFunLike.congr_fun (fderiv_comp_add_left (𝕜 := ℂ) (f := fun a => c a i j) (x := t) v) u

theorem derivativeAt_comp {c : Vec s → Mat r} {p : Vec d → Vec s} {t : Vec d}
    (hc : ∀ i j, DifferentiableAt ℂ (fun u => c u i j) (p t)) (hp : DifferentiableAt ℂ p t)
    (a : Vec d) : derivativeAt (c ∘ p) t a = derivativeAt c (p t) (fderiv ℂ p t a) := by
  ext i j
  exact DFunLike.congr_fun (fderiv_comp t (hc i j) hp) a

/-- The filtration frame in de Rham coordinates and the coefficients
of the connection are regular over the algebraic numbers in the
base tuple. The horizontal equation uses the coordinate differentials. -/
structure BaseDeRham (w : Vec s → Vec n) (c S : Vec s → Mat r) where
  Γ : Vec s → Fin n → Mat r
  flagRegular : ∀ i j, RegularOverAlgebraics w (fun v => (c v * S v) i j)
  connectionRegular : ∀ k i j, RegularOverAlgebraics w (fun v => Γ v k i j)
  horizontal : ∀ᶠ v in 𝓝 0, ∀ a : Vec s, derivativeAt c v a = -((∑ i, fderiv ℂ w v a i • Γ v i) * c v)

namespace BaseDeRham

variable {w : Vec s → Vec n} {c S : Vec s → Mat r} (D : BaseDeRham w c S)

include D in
/-- All the regularity and horizontality conditions hold after
translating the parameters by a sufficiently small vector. -/
theorem recenter :
    ∀ᶠ v in 𝓝 (0 : Vec s), Nonempty (BaseDeRham (fun t => w (v + t))
      (fun t => c (v + t)) (fun t => S (v + t))) := by
  have hf := eventually_all.mpr fun i => eventually_all.mpr fun j => (D.flagRegular i j).recenter
  have hΓ := eventually_all.mpr fun k => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => (D.connectionRegular k i j).recenter
  filter_upwards [hf, hΓ, D.horizontal.eventually_nhds] with v hf' hΓ' hh
  have ht : Tendsto (fun t : Vec s => v + t) (𝓝 0) (𝓝 v) := by
    simpa only [add_zero] using (continuous_const_add v).tendsto (0 : Vec s)
  refine ⟨⟨fun t => D.Γ (v + t), hf', hΓ', ?_⟩⟩
  filter_upwards [ht.eventually hh] with t h a
  rw [derivativeAt_shift, fderiv_comp_add_left]
  exact h a

include D in
/-- Pull back to a regular chart of the frame locus. Both the
projected coordinates and the variable frame must be regular
on this chart. -/
theorem pullback {x : Vec m} {C : Specialization.Chart x d} (hC : C.Regular)
    {p : Vec d → Vec s} (hp : AnalyticAt ℂ p 0) (hp₀ : p 0 = 0)
    (hw : AnalyticAt ℂ w 0) (hc : ∀ i j, AnalyticAt ℂ (fun v => c v i j) 0)
    (hc₀ : (c 0).det ≠ 0) (hr : ∀ i, RegularOverAlgebraics C.g (fun t => w (p t) i))
    {σ : Vec d → Mat r} (hσ : ∀ i j, RegularOverAlgebraics C.g (fun t => σ t i j)) :
    Nonempty (DeRhamComparison C.g (fun t => (c (p t))⁻¹ * σ t) (S ∘ p)) := by
  have ht : Tendsto p (𝓝 0) (𝓝 0) := by simpa only [hp₀] using hp.continuousAt.tendsto
  let A := fun t (k : Fin d) => ∑ i, fderiv ℂ (w ∘ p) t (Pi.single k 1) i • D.Γ (p t) i
  have hd (k : Fin d) (i : Fin n) :
      RegularOverAlgebraics C.g (fun t => fderiv ℂ (w ∘ p) t (Pi.single k 1) i) := by
    apply (hC.partial_of_regular (hr i) k).congr
    filter_upwards [(hw.comp_of_eq hp hp₀).eventually_analyticAt] with t h
    exact DFunLike.congr_fun (fderiv_apply h.differentiableAt i) (Pi.single k 1)
  have hA (k : Fin d) (i j : Fin r) : RegularOverAlgebraics C.g (fun t => A t k i j) := by
    simp only [A, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact RegularOverAlgebraics.sum Finset.univ fun l =>
      (hd k l).mul ((D.connectionRegular l i j).pullback C.analytic.continuousAt ht hr)
  have hdiff : ∀ᶠ t in 𝓝 (0 : Vec d), ∀ i j, DifferentiableAt ℂ (fun v => c v i j) (p t) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ht.eventually ((hc i j).eventually_analyticAt.mono fun _ h => h.differentiableAt)
  refine ⟨{ c := c ∘ p
            σ := σ
            F := fun t => c (p t) * S (p t)
            Γ := A
            analytic := fun i j => (hc i j).comp_of_eq hp hp₀
            invertible := by simpa only [Function.comp_apply, hp₀] using hc₀
            moving := ?_
            filtration := Eventually.of_forall fun _ => rfl
            horizontal := ?_
            frameRegular := hσ
            flagRegular := fun i j => (D.flagRegular i j).pullback C.analytic.continuousAt ht hr
            connectionRegular := hA }⟩
  · filter_upwards [ht.eventually ((analytic_det_frame hc).continuousAt.eventually_ne hc₀)] with t h
    exact Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr h)
  · filter_upwards [hp.eventually_analyticAt, ht.eventually hw.eventually_analyticAt, hdiff,
      ht.eventually D.horizontal] with t hpt hwt hct hh k
    rw [derivativeAt_comp hct hpt.differentiableAt, hh]
    simp only [A, fderiv_comp t hwt.differentiableAt hpt.differentiableAt,
      ContinuousLinearMap.comp_apply, Function.comp_apply]

end BaseDeRham
end ZilberPink.Coordinates
