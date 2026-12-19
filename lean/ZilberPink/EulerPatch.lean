import ZilberPink.EulerSum
import ZilberPink.LieDescentLocal
import ZilberPink.UpperChartsRegular
import ZilberPink.ArithmeticPatch

/-!
# Arithmetic patches from a global system with constant filtration
-/

namespace ZilberPink.Fuchsian

open Set Filter Coordinates AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r d : ℕ} {x : Space P} (L : (model P).ImmersedPlot (whole (Space P)) x d)

theorem regular_coord :
    RegularOverAlgebraics ((model P).chart L.j ∘ L.g) (coord ∘ L.g) := by
  refine ⟨MvPolynomial.X 1,MvPolynomial.X 0,?_⟩
  filter_upwards [L.chart] with t ht
  simp only [MvPolynomial.eval₂_X]
  let v := (model P).rep (L.g t) L.j
  change 1/v ≠ 0 ∧ coord (L.g t) = (coord (L.g t)/v)/(1/v)
  change v ≠ 0 at ht
  refine ⟨div_ne_zero one_ne_zero ht,?_⟩
  field_simp

theorem regular_constant {n : ℕ} {w : Vec d → Vec n} {a : ℂ} (ha : IsAlgebraic ℚ a) :
    RegularOverAlgebraics w (fun _ => a) := by
  let b : algebraicClosure ℚ ℂ := ⟨a,mem_algebraicClosure_iff.mpr ha⟩
  refine (RegularOverAlgebraics.polynomial (z := w) (MvPolynomial.C b)).congr (.of_forall fun t => ?_)
  exact MvPolynomial.eval₂_C _ _ _

namespace Realization

variable {V : Variation (model P) r} {A : ℂ → Mat r} (C : Realization V A)

theorem analytic_entry (x : Space P) (i j : Fin r) :
    AnalyticAt ℂ (fun z => C.C x z i j) (coord x) :=
  Complex.analyticAt_iff_eventually_differentiableAt.mpr
    ((C.equation_near x).mono fun _ h => (hasDerivAt_entry h.2 i j).differentiableAt)

theorem filtration_near (x : Space P) : (model P).Near x (fun y =>
    ∀ p, step V.label (C.C x (coord y) * V.H x y) p = C.filtration y p) := by
  refine ((V.openPatch x x (V.covers x)).and (C.overlap x)).mono fun y h p => ?_
  rw [← h.2 h.1,mul_assoc]
  exact (columnSpace_mul ..).trans (congrArg (fun T => (C.C y (coord y)).mulVec '' T)
    ((columnSpace_mul ..).trans (V.transition_step (V.covers y) h.1 p)))

variable (B : Mat r) (hd : B.det ≠ 0) (hb : ∀ i j, IsAlgebraic ℚ (B i j))
    (he : ∀ y p, C.filtration y p = step V.label B p)
    (hr : ∀ i j, RegularOverAlgebraics ((model P).chart L.j ∘ L.g) (fun t => A (coord (L.g t)) i j))

def arithmeticPatch : V.ArithmeticPatch L := by
  let q := coord ∘ L.g
  let c := C.C x ∘ q
  let S := fun t => (c t)⁻¹ * B
  have h₀ : q 0 = coord x := congrArg coord L.center
  have hw := L.plot.analytic_chart L.chart.self_of_nhds
  have hq : AnalyticAt ℂ q 0 := (regular_coord L).analyticAt hw
  have hc (i j) : AnalyticAt ℂ (fun t => c t i j) 0 :=
    (h₀.symm ▸ C.analytic_entry x i j).comp hq
  have hn : (c 0).det ≠ 0 := by change (C.C x (q 0)).det ≠ 0; rw [h₀]; exact C.det x
  have hu : ∀ᶠ t in 𝓝 (0 : Vec d), (c t).det ≠ 0 ∧ HasDerivAt (C.C x) (A (q t) * c t) (q t) :=
    hq.continuousAt.tendsto.eventually (h₀.symm ▸ C.equation_near x)
  have hm : ∀ᶠ t in 𝓝 0, c t * S t = B :=
    hu.mono fun t ht => by rw [show S t = (c t)⁻¹*B from rfl,← mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht.1),one_mul]
  have hf : HorizontalFrame V.label (V.H x ∘ L.g) S := by
    refine V.horizontalFrame_of_flags L.plot (L.center.symm ▸ V.covers x)
      (analytic_mul_frame (analytic_inverse_frame hc hn) (fun _ _ => analyticAt_const)) ?_
    have ha := C.filtration_near x
    rw [← L.center] at ha
    filter_upwards [hu,hm,L.plot.eventually_of_near ha] with t ht hh ha
    rw [L.center] at ha
    have hd' : (c t * S t).det ≠ 0 := hh.symm ▸ hd
    rw [Matrix.det_mul] at hd'
    refine ⟨right_ne_zero_of_mul hd',fun p => ?_⟩
    have hh' : step V.label (c t * S t) p = step V.label (c t * V.H x (L.g t)) p := by
      rw [hh,← he (L.g t) p]
      exact (ha p).symm
    unfold step at hh'
    simp only [columnSpace_mul] at hh'
    have hd'' := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht.1)
    exact (Matrix.mulVec_injective_of_isUnit hd'').image_injective hh'
  refine ⟨x,V.covers x,S,hf,c,hc,hn,Classical.choice ?_⟩
  obtain ⟨β,hβ,hder⟩ := (regular_coord L).coframe hw
  let Γ := fun t k => β t k • (-A (q t))
  refine ⟨⟨Γ,fun i j => (regular_constant (hb i j)).congr
    (hm.mono fun _ ht => congrArg (fun T : Mat r => T i j) ht.symm),
    fun k i j => (hβ k).mul (hr i j).negative,?_⟩⟩
  filter_upwards [hu,hder,hq.eventually_analyticAt] with t ht hb' hqt v
  have hj : derivativeAt c t v = fderiv ℂ q t v • (A (q t) * c t) := by
    ext i j
    have h := ((hasDerivAt_entry ht.2 i j).comp_hasFDerivAt t hqt.differentiableAt.hasFDerivAt).fderiv
    exact (DFunLike.congr_fun h v).trans (mul_comm _ _)
  simp only [Γ,smul_smul]
  rw [← Finset.sum_smul,← hb' v,smul_neg,neg_mul,neg_neg,smul_mul_assoc]
  exact hj

end Realization
end
end ZilberPink.Fuchsian
