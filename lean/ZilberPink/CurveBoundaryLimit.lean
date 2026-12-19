import ZilberPink.ADCRegular
import Mathlib.Analysis.Meromorphic.Order

/-!
# An affine chart at the limit of a meromorphic disk

Remove the common order of the coordinate vector. A coordinate
nonzero at the origin then trivializes the projective line.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {f : ℂ → X} {p : ℂ}

private theorem meromorphic_vector {v : ℂ → Vec n}
    (h : ∀ i, MeromorphicAt (fun z => v z i) p) : MeromorphicAt v p := by
  classical
  choose k hk using h
  let m := Finset.univ.sup k
  refine ⟨m,analyticAt_pi_iff.mpr fun i => ?_⟩
  have hi : k i ≤ m := Finset.le_sup (Finset.mem_univ i)
  have ha : AnalyticAt ℂ (fun z => (z-p)^(m-k i)) p := (analyticAt_id.sub analyticAt_const).pow _
  apply (ha.fun_smul (hk i)).congr
  exact .of_forall (fun z => by
    change (z-p)^(m-k i) • ((z-p)^k i • v z i) = (z-p)^m • v z i
    rw [smul_smul,← pow_add,Nat.sub_add_cancel hi])

theorem MeromorphicCurveAt.exists_limit_chart (hf : M.MeromorphicCurveAt f p) :
    ∃ (j : Fin n) (g : ℂ → Vec n), AnalyticAt ℂ g p ∧ g p j = 1 ∧
      ∀ᶠ z in 𝓝[≠] p, M.rep (f z) j ≠ 0 ∧ M.chart j (f z) = g z := by
  obtain ⟨i,hi,hv⟩ := hf
  let v := M.chart i ∘ f
  have hm : MeromorphicAt v p := meromorphic_vector hv
  have ht : meromorphicOrderAt v p ≠ ⊤ := by
    intro h
    obtain ⟨z,hi,hz⟩ := (hi.and (meromorphicOrderAt_eq_top_iff.mp h)).exists
    exact (div_ne_zero hi hi) (congrFun hz i)
  obtain ⟨m,he⟩ := WithTop.ne_top_iff_exists.mp ht
  obtain ⟨a,ha,hn,he⟩ := (meromorphicOrderAt_eq_int_iff hm).mp he.symm
  have hne : ∃ j, a p j ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨j,hj⟩ := hne
  have hb := analyticAt_pi_iff.mp ha
  let g := fun z k => a z k / a z j
  refine ⟨j,g,analyticAt_pi_iff.mpr (fun k => (hb k).div (hb j) hj),div_self hj,?_⟩
  filter_upwards [hi,he,((hb j).continuousAt.eventually_ne hj).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with z hi he hj hz
  have hpow : (z-p)^m ≠ 0 := zpow_ne_zero _ (sub_ne_zero.mpr hz)
  have hu (k : Fin n) : M.rep (f z) k / M.rep (f z) i = (z-p)^m * a z k := congrFun he k
  refine ⟨?_,funext fun k => ?_⟩
  · intro h
    exact (mul_ne_zero hpow hj) (by rw [← hu,h,zero_div])
  change M.rep (f z) k / M.rep (f z) j = a z k / a z j
  rw [← div_div_div_cancel_right₀ hi,hu,hu,mul_div_mul_left _ _ hpow]

end ZilberPink.Coordinates.ProjectiveModel
