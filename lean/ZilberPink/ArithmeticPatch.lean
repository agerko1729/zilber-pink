import ZilberPink.BaseDeRham
import ZilberPink.FrameTuple
import ZilberPink.PrimeChartPlot
import ZilberPink.ShiftFrame

/-!
# Local coordinates for a horizontal graph

Start with a base parametrization and a holomorphic matrix taking
a flat marking to de Rham coordinates. Pair normalized projective
coordinates with the entries of this matrix. The relative marking
in the resulting frame space is the inverse comparison times the
variable matrix.
-/

namespace ZilberPink.Coordinates.Variation

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r s : ℕ} {M : ProjectiveModel X n} (V : Variation M r) {x : X}

/-- Local data in a single Betti marking. Only the de Rham flag
frame and the connection coefficients must be regular over the
algebraic numbers in projective coordinates. -/
structure ArithmeticPatch (L : M.ImmersedPlot (whole X) x s) where
  i : X
  mem : x ∈ V.patch i
  S : Vec s → Mat r
  frame : HorizontalFrame V.label (V.H i ∘ L.g) S
  c : Vec s → Mat r
  analytic : ∀ i j, AnalyticAt ℂ (fun t => c t i j) 0
  invertible : (c 0).det ≠ 0
  deRham : BaseDeRham (M.chart L.j ∘ L.g) c S

namespace ArithmeticPatch

variable {V} {L : M.ImmersedPlot (whole X) x s} (D : V.ArithmeticPatch L)

/-- Center in the frame space above affine coordinates `w`. -/
noncomputable def lift (w : Vec n) : Vec (n + r * r) :=
  FrameTuple.pack w (D.c (L.q w))

/-- All the patch conditions at a shifted base parameter. -/
structure Shift (v : Vec s) : Prop where
  chart : ∀ᶠ t in 𝓝 (0 : Vec s), M.rep (L.g (v + t)) L.j ≠ 0
  base : AnalyticAt ℂ (fun t => M.chart L.j (L.g (v + t))) 0
  immersed : Function.Injective (fderiv ℂ (fun t => M.chart L.j (L.g (v + t))) 0)
  mem : L.g v ∈ V.patch D.i
  frame : HorizontalFrame V.label (fun t => V.H D.i (L.g (v + t))) (fun t => D.S (v + t))
  analytic : ∀ i j, AnalyticAt ℂ (fun t => D.c (v + t) i j) 0
  invertible : (D.c v).det ≠ 0
  deRham : Nonempty (BaseDeRham (fun t => M.chart L.j (L.g (v + t)))
    (fun t => D.c (v + t)) (fun t => D.S (v + t)))

theorem eventually_shift : ∀ᶠ v in 𝓝 0, D.Shift v := by
  have ha := L.plot.analytic_chart L.chart.self_of_nhds
  have hi : ∀ᶠ v in 𝓝 (0 : Vec s), Function.Injective (fderiv ℂ (M.chart L.j ∘ L.g) v) :=
    ha.fderiv.continuousAt (ContinuousLinearMap.isOpen_injective.mem_nhds L.immersed)
  have hc : ∀ᶠ v in 𝓝 (0 : Vec s), ∀ i j, AnalyticAt ℂ (fun t => D.c t i j) v :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (D.analytic i j).eventually_analyticAt
  have hm : L.g 0 ∈ V.patch D.i := by rw [L.center]; exact D.mem
  filter_upwards [L.chart.eventually_nhds, ha.eventually_analyticAt, hi,
    L.plot.eventually_of_near (V.openPatch _ _ hm), V.eventually_horizontalFrame L.plot hm D.frame,
    hc, (analytic_det_frame D.analytic).continuousAt.eventually_ne D.invertible,
    D.deRham.recenter] with v hj hv hi' hm' hf hca hcn hd
  have h : AnalyticAt ℂ (fun t : Vec s => v + t) 0 := analyticAt_const.add analyticAt_id
  have ht : Tendsto (fun t : Vec s => v + t) (𝓝 0) (𝓝 v) := by
    simpa only [add_zero] using h.continuousAt.tendsto
  refine ⟨ht.eventually hj, hv.comp_of_eq h (add_zero v), ?_, hm', hf,
    fun i j => (hca i j).comp_of_eq h (add_zero v), hcn, hd⟩
  change Function.Injective (fderiv ℂ (fun t => (M.chart L.j ∘ L.g) (v + t)) 0)
  rwa [fderiv_comp_add_left, add_zero]

variable {w : Vec n}

/-- The parameter map subtracts the shifted center. In particular
the moving frame on the lifted graph has marking identity. -/
noncomputable def frameChart (h : D.Shift (L.q w)) (hq : AnalyticAt ℂ L.q w) :
    V.FrameChart (D.lift w) where
  s := s
  base t := L.g (L.q w + t)
  j := L.j
  chart := h.chart
  analytic := h.base
  immersed := h.immersed
  i := D.i
  mem := by simpa only [add_zero] using h.mem
  S t := D.S (L.q w + t)
  frame := h.frame
  π z := L.q (FrameTuple.base n r z) - L.q w
  π₀ := by simp [lift]
  projection := (hq.comp_of_eq (FrameTuple.analytic_base n r _) (by simp [lift])).fun_sub
    analyticAt_const
  θ z := (D.c (L.q w + (L.q (FrameTuple.base n r z) - L.q w)))⁻¹ * FrameTuple.matrix n r z
  θ₀ := by
    simp only [lift, FrameTuple.base_pack, sub_self, add_zero, FrameTuple.matrix_pack]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.invertible)
  marking i j := by
    let p := fun z => L.q (FrameTuple.base n r z) - L.q w
    have hp : AnalyticAt ℂ p (D.lift w) := (hq.comp_of_eq
      (FrameTuple.analytic_base n r _) (by simp [lift])).fun_sub analyticAt_const
    have hp₀ : p (D.lift w) = 0 := by simp [p, lift]
    have hc : (D.c (L.q w + 0)).det ≠ 0 := by simpa only [add_zero] using h.invertible
    have ha (k : Fin r) := (analytic_inverse_frame (A := fun t => D.c (L.q w + t))
      h.analytic hc i k).comp_of_eq hp hp₀
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      (ha k).fun_mul (FrameTuple.analytic_matrix n r _ k j)

end ArithmeticPatch
end ZilberPink.Coordinates.Variation
