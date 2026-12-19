import ZilberPink.AAPGraph
import ZilberPink.AAPCoordinates

/-!
# Dimension of the exact locus after adjoining a polynomial value
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates Separation PrimeChart MvPolynomial
open scoped Topology
noncomputable section

variable {n m : ℕ}

theorem graph_tangent_injective {G : Spec (n+1)} {p : JetRing n} (hp : graphEquation p ∈ G.asIdeal)
    (x : Vec (n+1)) :
    Function.Injective ((selectMap Fin.succ).toLinearMap.domRestrict (zariskiTangent G x)) := by
  let P : Vec (n+1) →L[ℂ] Vec n := selectMap Fin.succ
  let H : Vec (n+1) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  let f := fun y : Vec n => eval y p
  have hf : AnalyticAt ℂ f (P x) := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) p
  have he : (fun y => eval y (graphEquation p)) = (fun y => H y - (f ∘ P) y) :=
    funext (eval_graphEquation p)
  have hd (v : zariskiTangent G x) : v.val 0 = fderiv ℂ f (P x) (P v.val) := by
    have h := (mem_zariskiTangent _ _ _).mp v.property _ hp
    rw [he,fderiv_fun_sub H.differentiableAt (hf.comp (P.analyticAt x)).differentiableAt,
      fderiv_comp _ hf.differentiableAt P.differentiableAt,H.fderiv,P.fderiv] at h
    exact sub_eq_zero.mp h
  intro v w hv
  change P v.val = P w.val at hv
  apply Subtype.ext
  ext i
  induction i using Fin.cases with
  | zero => rw [hd,hd,hv]
  | succ i => exact congrFun hv i

namespace MaximalSystem

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec n} (N : MaximalSystem L u z)

private theorem projection_eq {t : ℕ → Vec m} (G : MaximalSystem L u t) (i : Fin n ↪ Fin m)
    (he : z = fun a => t a ∘ i) (hu : Tendsto u (L : Filter ℕ) atTop) :
    ∀ᶠ a in (L : Filter ℕ), LocallyOnto i (t a) (G.prime a) (N.prime a) ∧
      (zariskiTangent (G.prime a) (t a)).map (selectMap i).toLinearMap =
        zariskiTangent (N.prime a) (z a) := by
  subst z
  exact (G.exact_onto i N hu).and (G.exact_tangent_projection i N hu)

theorem graph_dimension {q : ℕ → JetRing n} (G : MaximalSystem L u (fun a => graphTuple (q a) (z a)))
    (hu : Tendsto u (L : Filter ℕ) atTop) (hq : LowHeight L u q) :
    ∀ᶠ a in (L : Filter ℕ), dimension G.s = dimension N.s ∧
      ∀ y ∈ PrimeChart.locus (N.prime a), graphTuple (q a) y ∈ PrimeChart.locus (G.prime a) := by
  have h : ∀ᶠ a in (L : Filter ℕ), graphEquation (q a) ∈ (G.prime a).asIdeal := by
    apply (G.low_iff hu (low_graphEquation hu hq)).mpr
    exact .of_forall fun _ => by simp [eval_graphEquation,graphTuple]
  have hπ := N.projection_eq G (Fin.succEmb n) (funext fun a => (graph_section _ _).symm) hu
  filter_upwards [h,hπ,N.system.zero,G.system.zero] with a he ht hn hg
  refine ⟨?_,graph_locus (N.chart a).center_mem he ht.1⟩
  have hd := LinearMap.finrank_range_of_inj (graph_tangent_injective he (graphTuple (q a) (z a)))
  rw [LinearMap.range_domRestrict] at hd
  change Module.finrank ℂ ((zariskiTangent (G.prime a) _).map (selectMap (Fin.succEmb n)).toLinearMap) = _ at hd
  rw [ht.2] at hd
  exact (((G.chart a).finrank_zariskiTangent hg).symm.trans hd.symm).trans
    ((N.chart a).finrank_zariskiTangent hn)

end MaximalSystem
end
end ZilberPink.Precision.Locus
