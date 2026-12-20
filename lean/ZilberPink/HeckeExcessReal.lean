import ZilberPink.HeckeExcessIndependent
import ZilberPink.HeckeExcessSystem
import ZilberPink.LegendreAutMap
import ZilberPink.LegendreGraphShift
import ZilberPink.LegendreModularFiber

/-!
# Dependent Legendre trajectories in prescribed markings
-/

namespace ZilberPink.Legendre.HeckeExcess

open Filter Function Set Coordinates UpperCharts PlaneGraph
open scoped Topology
noncomputable section

def operator (i : Patch) (C : MatchCurve) : Mat 2 :=
  legendreFrame i.sol (C.y 0) * ((C.B 0)⁻¹ * C.A 0) * (PlaneGraph.frame C.x C.x)⁻¹

theorem operator_pick (C : MatchCurve) : operator (Patch.pick (C.y 0)) C = C.betti := by
  change PlaneGraph.frame (C.y 0) (C.y 0) * ((C.B 0)⁻¹ * C.A 0) * (PlaneGraph.frame C.x C.x)⁻¹ = _
  rw [←C.deRham_eq,deRhamMap,←mul_assoc,←mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_frame C.hy)),one_mul,mul_assoc,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_frame C.hx)),mul_one]

theorem operator_det {i : Patch} {C : MatchCurve} (h : C.y 0 ∈ i.region) : (operator i C).det ≠ 0 := by
  simp only [operator,Matrix.det_mul]
  exact mul_ne_zero (mul_ne_zero (i.independent h) (mul_ne_zero (inv_det C.det_B) C.det_A)) (inv_det (det_frame C.hx))

theorem operator_matches {i : Patch} {C : MatchCurve} (h : C.y 0 ∈ i.region) :
    ∀ᶠ t in 𝓝 0, Matches (operator i C) ((Patch.pick C.x).value (C.x+t)) (i.value (C.y t)) := by
  let j := Patch.pick (C.y 0)
  have hj := mem_pick C.hy
  let T := (Int.castRingHom ℂ).mapMatrix (Patch.transition i j (C.y 0) : Patch.ZMat)
  have hT : legendreFrame i.sol (C.y 0) = T * legendreFrame j.sol (C.y 0) :=
    legendreFrame_change _ (j.analytic_solution hj) ((Patch.near_sol_transition h hj).mono fun _ he => he.symm)
  have he : operator i C = T * C.betti := by
    rw [←operator_pick]
    simp only [operator,hT,mul_assoc]
    rfl
  rw [he]
  have hu : ∀ᶠ w in 𝓝 (C.y 0), Matches T (j.value w) (i.value w) := by
    filter_upwards [i.isOpen.mem_nhds h,j.isOpen.mem_nhds hj,Patch.near_transition h hj] with w hw hv he
    have hh := Patch.mobius hw hv
    rw [he] at hh
    exact hh
  exact ((C.analytic.continuousAt.eventually hu).and C.betti_matches).mono fun _ hh => hh.1.compose hh.2

theorem value_surjective (w : ℂ) : ∃ z : ℂ, 0 < z.im ∧ HeckeDrive.value z = w := by
  obtain ⟨x,hx,hy,rfl⟩ := exists_jInvariant w
  let i := Patch.pick x
  have hi := Patch.covers hx hy
  exact ⟨i.value x,i.positive_value hi,Delta.J_patch i hi⟩

variable {k : ℕ} {G : Family k} {p : MvPolynomial (Fin k) ℂ}

theorem real_pair (P : Fin k → Patch) {x : ℂ} (hx : x ∉ twice) (hg : ∀ i, (G i).x = x)
    (hP : ∀ i, (G i).y 0 ∈ (P i).region) (hn : p ≠ 0) (h : Vanishes p G) :
    ∃ i j, i ≠ j ∧ RealMap (operator (P j) (G j) * (operator (P i) (G i))⁻¹) := by
  by_contra! hr
  let M i := operator (P i) (G i)
  let a := Patch.pick x
  have ha := mem_pick hx
  have hd (i) : (M i).det ≠ 0 := operator_det (hP i)
  have hm (i) : ∀ᶠ t in 𝓝 0, Matches (M i) (a.value (x+t)) ((P i).value ((G i).y t)) := by
    simpa only [hg] using operator_matches (hP i)
  have hu (i) : a.value x ∈ upper (M i) := by
    have hh := (hm i).self_of_nhds
    rw [add_zero] at hh
    exact ⟨hh.denom_ne (hd i),by rw [run_eq hh (hd i)]; exact (P i).positive_value (hP i)⟩
  have he : ∀ᶠ z in 𝓝 (a.value x), MvPolynomial.eval (fun i => HeckeDrive.value (run (M i) z)) p = 0 := by
    rw [← (a.analytic_value ha).hasStrictDerivAt.map_nhds_eq (a.deriv_value_ne ha),eventually_map,translate x]
    have he (i) : ∀ᶠ t in 𝓝 0, HeckeDrive.value (run (M i) (a.value (x+t))) = values G t i := by
      filter_upwards [hm i,(G i).analytic.continuousAt.eventually ((P i).isOpen.mem_nhds (hP i))] with t ht ht'
      rw [run_eq ht (hd i)]
      exact Delta.J_patch _ ht'
    filter_upwards [eventually_all.mpr he,h] with t ht ht'
    rwa [funext ht]
  apply hn
  refine MvPolynomial.funext fun y => ?_
  choose b hb he' using fun i => value_surjective (y i)
  have hv := independent value_modular hb hd hu hr
    (P:=fun z => MvPolynomial.eval z p) (fun z => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p) he
  simpa only [show HeckeDrive.value ∘ b = y from funext he',map_zero] using hv

end
end ZilberPink.Legendre.HeckeExcess
