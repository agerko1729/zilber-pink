import ZilberPink.SpinInnerPieces
import ZilberPink.GradingMatchCover
import ZilberPink.SpinGraphPlane
import ZilberPink.ComparisonGraphLocal
import ZilberPink.LegendreSimpleBranch
import ZilberPink.BelyiCriterion

/-!
# Local rational isometries of a moving ternary period map have algebraic graphs
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open Matrix Rotation FiniteMonodromy
variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B C : Mat 3}

theorem Isom.torus {e : RationalChange 3} (he : Isom Q e)
    (hB : Polarized 0 a Q B) (hC : Polarized 0 a Q C) (hs : Shape a)
    {v : Vec 3} (hn : v ≠ 0) (hv : v ∈ piece a B 1) (hv' : e.l.mulVec v ∈ piece a C 1) (z : ℂ) :
    e.act (torusOperator 0 a B z) = torusOperator 0 a C z := by
  have hP := e.polarized_pushPairing hB
  rw [e.pushPairing_eq he] at hP
  have hk : e.l.mulVec v ≠ 0 := by
    intro h
    have hh := congrArg e.v.mulVec h
    rw [mulVec_mulVec,e.vl,one_mulVec,mulVec_zero] at hh
    exact hn hh
  have hh (p) : e.l.mulVec '' piece a B p = piece a (e.l*B) p := (columnSpace_mul ..).symm
  have hm : e.l.mulVec v ∈ piece a (e.l*B) 1 := (hh 1) ▸ mem_image_of_mem _ hv
  exact e.act_torusOperator hB.basis hC.basis
    (fun p => (hh p).trans (pieces_eq_top hP hC hs hk hm hv' p)) z

open AffineLine MvPolynomial
variable {P : Finset ℂ} {V : Variation (model P) 3}

theorem equation_of_isom (hw : V.weight = 0) (hs : Shape V.label) (hp : 0 < V.data.p (whole (Space P)))
    {i : Space P} {e : RationalChange 3} (he : Isom (V.Q i) e) {x : ℂ} {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f x)
    (h : ∀ᶠ t in 𝓝 x, ∃ u v : Space P, coord u = t ∧ coord v = f t ∧ u ∈ V.patch i ∧ v ∈ V.patch i ∧
      ∃ w : Vec 3, w ≠ 0 ∧ w ∈ piece V.label (V.H i u) 1 ∧ e.l.mulVec w ∈ piece V.label (V.H i v) 1) :
    ∃ p : Plane.Poly, (∀ᶠ t in 𝓝 x, eval ![t,f t] p = 0) ∧ ∃ᶠ t in 𝓝 x, eval ![t,f t] (pderiv 1 p) ≠ 0 := by
  let L : WeightedVariation (ThreePointOptima.base P).M 0 := ⟨3,V,hw⟩
  obtain ⟨S,hS,hn,hm⟩ := L.countable_selfMatch hp
  have ha : AnalyticAt ℂ (fun t : ℂ => x+t) 0 := analyticAt_const.add analyticAt_id
  have ht : Tendsto (fun t : ℂ => x+t) (𝓝 0) (𝓝 x) := by simpa only [add_zero] using ha.continuousAt.tendsto
  have hh : ∀ᶠ t in 𝓝 0, ∃ z ∈ locus S, Plane.coords (P:=P) (Q:=P) z = ![x+t,f (x+t)] := by
    filter_upwards [ht.eventually h] with t h'
    obtain ⟨u,v,hu,hv,h₁,h₂,w,h₃,h₄,h₅⟩ := h'
    have hb : L.OrbitMatch L u v := by
      apply L.orbitMatch_marked_representation L h₁ h₂ (e.reverse.regularHom_act _)
      intro z _
      have hu' := V.polarized _ _ h₁
      have hv' := V.polarized _ _ h₂
      change e.reverse.act (torusOperator V.weight V.label (V.H i v) z) = torusOperator V.weight V.label (V.H i u) z
      rw [hw] at hu' hv' ⊢
      rw [←he.torus hu' hv' hs h₃ h₄ h₅ z,e.reverse_act]
    exact ⟨⟨u,v⟩,hm u v hb,by simp only [Plane.coords,hu,hv]⟩
  have hg : AnalyticAt ℂ (fun t : ℂ => f (x+t)) 0 := (show AnalyticAt ℂ f (x+0) by simpa using hf).comp ha
  obtain ⟨p,hp',hz⟩ := Plane.equation (P:=P) (Q:=P) hS hn hg hh
  obtain ⟨q,hq,hq'⟩ := Legendre.PlaneGraph.frequently_simple hp' hz
  have hr : Tendsto (fun t : ℂ => t-x) (𝓝 x) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℂ => t-x) x by fun_prop).tendsto
  refine ⟨q,?_,fun h => hq' (ht.eventually h)⟩
  filter_upwards [hr.eventually hq] with t hu
  simpa only [add_sub_cancel] using hu

end
end ZilberPink.Fuchsian.SpinSquare
