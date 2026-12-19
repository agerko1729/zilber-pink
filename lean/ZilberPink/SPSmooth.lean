import ZilberPink.SPVariety
import ZilberPink.MTBlock
import ZilberPink.MTPullback
import ZilberPink.SmoothMarkedDescent

/-!
# Smoothness of the Segre product

On the standard patch indexed by a pair, one column and one
row recover the two normalized coordinate vectors. Concatenate
the two systems of local projection coordinates.
-/

namespace ZilberPink.Coordinates

open Set Filter HodgeSum
open scoped Topology

variable {n m d e : ℕ}

namespace Segre

theorem analyticAt_restrict (f : Fin m → Fin n) (v : Vec n) : AnalyticAt ℂ (fun u : Vec n => u ∘ f) v :=
  analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id (f i)

theorem analyticAt_tensor {x : Vec d} {f : Vec d → Vec n} {g : Vec d → Vec m}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : AnalyticAt ℂ (fun t => tensor (f t) (g t)) x :=
  analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp hf (finProdFinEquiv.symm i).1).mul
    (analyticAt_pi_iff.mp hg (finProdFinEquiv.symm i).2)

theorem analyticAt_append {x : Vec d} {f : Vec d → Vec n} {g : Vec d → Vec m}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x) : AnalyticAt ℂ (fun t => Fin.append (f t) (g t)) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [Fin.append_left] using analyticAt_pi_iff.mp hf j
  · simpa only [Fin.append_right] using analyticAt_pi_iff.mp hg j

end Segre

namespace ProjectiveModel

open Segre

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
    (M : ProjectiveModel X n) (N : ProjectiveModel T m)

theorem smoothOfDim_segre (hM : M.SmoothOfDim d) (hN : N.SmoothOfDim e) :
    (M.segre N).SmoothOfDim (d+e) := by
  intro x
  obtain ⟨i, hi, A, F, hF, hg, hr⟩ := hM x.fst
  obtain ⟨j, hj, B, G, hG, hh, hs⟩ := hN x.snd
  let J := Fin.append (fun a => index (A a) j) (fun b => index i (B b))
  let S := fun t : Vec (d+e) => tensor (F (left t)) (G (right t))
  let q := fun y => (M.segre N).chart (index i j) y ∘ J
  have hleft (y : M.Product N) (hy : N.rep y.snd j ≠ 0) : left (q y) = M.chart i y.fst ∘ A := by
    funext a
    simp only [q, J, left, Function.comp_apply, Fin.append_left]
    exact congrFun (M.segre_chart_col N hy) (A a)
  have hright (y : M.Product N) (hy : M.rep y.fst i ≠ 0) : right (q y) = N.chart j y.snd ∘ B := by
    funext b
    simp only [q, J, right, Function.comp_apply, Fin.append_right]
    exact congrFun (M.segre_chart_row N hy) (B b)
  have hl : AnalyticAt ℂ (left : Vec (d+e) → Vec d) (q x) := analyticAt_restrict _ _
  have hk : AnalyticAt ℂ (right : Vec (d+e) → Vec e) (q x) := analyticAt_restrict _ _
  refine ⟨index i j, (M.segre_nonzero_iff N).mpr ⟨hi, hj⟩, J, S, ?_, ?_, ?_⟩
  · exact analyticAt_tensor (hF.comp_of_eq hl (hleft x hj)) (hG.comp_of_eq hk (hright x hi))
  · have htl := hl.continuousAt.tendsto
    have htr := hk.continuousAt.tendsto
    rw [hleft x hj] at htl
    rw [hright x hi] at htr
    filter_upwards [htl.eventually hg, htr.eventually hh] with t ht hu
    obtain ⟨hl, y, hy, hfy⟩ := ht
    obtain ⟨hk, z, hz, hgz⟩ := hu
    let v : M.Product N := ⟨y, z⟩
    have He : (M.segre N).chart (index i j) v = S t := by
      rw [segre_chart]
      exact congrArg₂ tensor hfy hgz
    refine ⟨?_, v, (M.segre_nonzero_iff N).mpr ⟨hy, hz⟩, He⟩
    change S t ∘ J = t
    rw [← He]
    change q v = t
    apply ext_vec
    · exact (hleft v hz).trans ((congrArg (· ∘ A) hfy).trans hl)
    · exact (hright v hy).trans ((congrArg (· ∘ B) hgz).trans hk)
  · refine (((M.regular_fst N).preimage_near hr).and ((M.regular_snd N).preimage_near hs)).mono fun y hy => ?_
    refine ⟨(M.segre_nonzero_iff N).mpr ⟨hy.1.1, hy.2.1⟩, ?_⟩
    change S (q y) = _
    rw [segre_chart]
    unfold S
    rw [hleft y hy.2.1, hright y hy.1.1]
    exact congrArg₂ tensor hy.1.2 hy.2.2

theorem smooth_segre [IrreducibleSpace X] [IrreducibleSpace T] (hs : M.Smooth) (ht : N.Smooth) :
    (M.segre N).Smooth :=
  (M.smoothOfDim_segre N hs.2 ht.2).smooth

end ProjectiveModel
end ZilberPink.Coordinates
