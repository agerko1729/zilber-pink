import ZilberPink.AAYOmega
import ZilberPink.AVAdjoint
import ZilberPink.AAETangent
import ZilberPink.ZOLifts

/-!
# Differential of the discrepancy on a projected tangent space
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

open scoped Matrix.Norms.Frobenius

def framePack (r : ℕ) : Mat r ≃L[ℂ] Vec (r*r) :=
  (EndHodge.unpackEquiv r).symm.toContinuousLinearEquiv

theorem framePack_index (A : Mat r) (i j : Fin r) : framePack r A (finProdFinEquiv (i,j)) = A i j :=
  EndHodge.pack_index _ _ _

theorem analyticAt_matrix {m : ℕ} {f : Vec m → Mat r} {z : Vec m}
    (h : ∀ i j, AnalyticAt ℂ (fun t => f t i j) z) : AnalyticAt ℂ f z := by
  have he : AnalyticAt ℂ (framePack r ∘ f) z := by
    refine analyticAt_pi_iff.mpr fun i => ?_
    obtain ⟨⟨k,l⟩,rfl⟩ := finProdFinEquiv.surjective i
    simpa only [Function.comp_apply,framePack_index] using h k l
  have hh : (framePack r).symm ∘ (framePack r ∘ f) = f := funext fun t => (framePack r).symm_apply_apply _
  rw [← hh]
  exact ((framePack r).symm.analyticAt _).comp he

theorem fderiv_matrix {m : ℕ} {f : Vec m → Mat r} {z : Vec m}
    (h : DifferentiableAt ℂ f z) : (fderiv ℂ f z).toLinearMap = derivativeAt f z := by
  apply LinearMap.ext
  intro v
  ext i j
  let p := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  exact (DFunLike.congr_fun (p.hasFDerivAt.comp _ h.hasFDerivAt).fderiv v).symm

theorem marking_one : D.marking (D.graph x) = 1 := by
  simp only [marking,graph,lift,FrameTuple.base_pack,FrameTuple.matrix_pack,L.origin]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr D.invertible)

theorem marking_analytic : AnalyticAt ℂ D.marking (D.graph x) := by
  have h : D.Shift (L.q (M.chart L.j x)) := L.origin.symm ▸ D.eventually_shift.self_of_nhds
  rw [← D.marking_eq h L.analytic]
  exact analyticAt_matrix (D.frameChart h L.analytic).marking

def comparisonFrame := D.c ∘ parameter (L := L) (r := r)

theorem comparisonFrame_analytic : AnalyticAt ℂ D.comparisonFrame (D.graph x) :=
  (analyticAt_matrix D.analytic).comp_of_eq D.parameter_analytic D.parameter_zero

theorem near_marking_mul : ∀ᶠ w in 𝓝 (D.graph x),
    (D.comparisonFrame w).det ≠ 0 ∧ D.comparisonFrame w * D.marking w = FrameTuple.matrix n r w := by
  have h : (D.comparisonFrame (D.graph x)).det ≠ 0 := by
    rw [comparisonFrame,Function.comp_apply,D.parameter_zero]
    exact D.invertible
  have ht : Continuous (fun A : Mat r => A.det) := continuous_id.matrix_det
  filter_upwards [(ht.continuousAt.comp D.comparisonFrame_analytic.continuousAt).eventually_ne h] with w hw
  exact ⟨hw,Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hw)⟩

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec (n+r*r)} (N : Locus.MaximalSystem I u z)

theorem base_differential (hz : Tendsto z (I : Filter ℕ) (𝓝 (D.graph x)))
    (hr : ∀ᶠ a in (I : Filter ℕ), ∀ᶠ w in 𝓝 (z a), w ∈ PrimeChart.locus (N.prime a) → RepresentsBase (L := L) w) :
    ∀ᶠ a in (I : Filter ℕ), ∀ v ∈ PrimeChart.zariskiTangent (N.prime a) (z a),
      fderiv ℂ (M.chart L.j ∘ L.g) (parameter (L := L) (z a)) (fderiv ℂ (parameter (L := L)) (z a) v) =
        FrameTuple.base n r v := by
  let p := parameter (r := r) (L := L)
  let b := M.chart L.j ∘ L.g
  let R := Locus.selectMap (Fin.castAdd (r*r) : Fin n → Fin ν)
  have hb := L.plot.analytic_chart L.chart.self_of_nhds
  have ht : Tendsto (p ∘ z) (I : Filter ℕ) (𝓝 0) :=
    D.parameter_zero ▸ D.parameter_analytic.continuousAt.tendsto.comp hz
  filter_upwards [N.system.zero,hr,hz.eventually D.parameter_analytic.eventually_analyticAt,
    ht.eventually hb.eventually_analyticAt] with a hn hr hp hb v hv
  change AnalyticAt ℂ b (p (z a)) at hb
  change AnalyticAt ℂ p (z a) at hp
  let C := N.chart a
  rw [show N.prime a = C.prime from rfl,C.zariskiTangent_eq hn] at hv
  obtain ⟨w,rfl⟩ := hv
  have hg : Tendsto C.c (𝓝 0) (𝓝 (z a)) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  have he : (b ∘ p) ∘ C.c =ᶠ[𝓝 0] R ∘ C.c := by
    filter_upwards [hg.eventually hr,C.eventually_locus hn] with t h ht
    exact h ht
  have hd := he.fderiv_eq (𝕜 := ℂ)
  have hh : DifferentiableAt ℂ (b ∘ p) (z a) := (hb.comp hp).differentiableAt
  rw [fderiv_comp _ (C.center.symm ▸ hh) C.analytic.differentiableAt,
    fderiv_comp _ R.differentiableAt C.analytic.differentiableAt,C.center,R.fderiv,
    fderiv_comp _ hb.differentiableAt hp.differentiableAt] at hd
  exact DFunLike.congr_fun hd w

theorem near_marking_differential : ∀ᶠ w in 𝓝 (D.graph x), ∀ v : Vec ν,
    fderiv ℂ (M.chart L.j ∘ L.g) (parameter (L := L) w) (fderiv ℂ (parameter (L := L)) w v) = FrameTuple.base n r v →
    framePack r (D.comparisonFrame w * fderiv ℂ D.marking w v) = (D.connectionRows w).mulVec v := by
  let p := parameter (r := r) (L := L)
  have ht : Tendsto p (𝓝 (D.graph x)) (𝓝 0) := D.parameter_zero ▸ D.parameter_analytic.continuousAt.tendsto
  have hc := eventually_all.mpr fun i => eventually_all.mpr fun j => (D.analytic i j).eventually_analyticAt
  filter_upwards [D.near_marking_mul.eventually_nhds,D.marking_analytic.eventually_analyticAt,
    D.parameter_analytic.eventually_analyticAt,ht.eventually D.deRham.horizontal,ht.eventually hc] with w he hm hp hh hc v hbase
  change AnalyticAt ℂ p w at hp
  change fderiv ℂ (M.chart L.j ∘ L.g) (p w) (fderiv ℂ p w v) = FrameTuple.base n r v at hbase
  let C := D.comparisonFrame
  let T := ∑ i, FrameTuple.base n r v i • D.deRham.Γ (p w) i
  have hC (i j) : DifferentiableAt ℂ (fun w => C w i j) w := ((hc i j).comp hp).differentiableAt
  have hM (i j) : DifferentiableAt ℂ (fun w => D.marking w i j) w :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).differentiableAt.comp _ hm.differentiableAt
  have hd : derivativeAt C w v = -(T * C w) := by
    change derivativeAt (D.c ∘ p) w v = _
    rw [derivativeAt_comp (fun i j => (hc i j).differentiableAt) hp.differentiableAt,hh,hbase]
    rfl
  have hf : derivativeAt (FrameTuple.matrix n r) w v = FrameTuple.matrix n r v := by
    ext i j
    let J := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin ν => ℂ) (Fin.natAdd n (finProdFinEquiv (i,j)))
    change fderiv ℂ J w v = J v
    rw [J.fderiv]
  have heq : (fun w => C w * D.marking w) =ᶠ[𝓝 w] FrameTuple.matrix n r := he.mono fun _ h => h.2
  rw [← derivativeAt_congr heq,derivativeAt_mul hC hM,hd,neg_mul,mul_assoc,show C w * D.marking w = _ from heq.self_of_nhds,
    ← fderiv_matrix hm.differentiableAt,← sub_eq_add_neg,sub_eq_iff_eq_add] at hf
  ext k
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  rw [connectionRows,FrameTuple.omega_apply,framePack_index]
  exact congrArg (fun A : Mat r => A i j) hf

theorem marking_differential (hz : Tendsto z (I : Filter ℕ) (𝓝 (D.graph x)))
    (hr : ∀ᶠ a in (I : Filter ℕ), ∀ᶠ w in 𝓝 (z a), w ∈ PrimeChart.locus (N.prime a) → RepresentsBase (L := L) w) :
    ∀ᶠ a in (I : Filter ℕ), ∀ v ∈ PrimeChart.zariskiTangent (N.prime a) (z a),
      framePack r (D.comparisonFrame (z a) * fderiv ℂ D.marking (z a) v) =
        (D.connectionRows (z a)).mulVec v := by
  filter_upwards [D.base_differential N hz hr,hz.eventually D.near_marking_differential] with a hb he v hv
  exact he v (hb v hv)

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
