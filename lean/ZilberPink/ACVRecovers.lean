import ZilberPink.ACVProjects

/-!
# Leading components of a rescaled subspace

Projection onto all grades at least k is a linear map.
The image of a fixed subspace under this map is closed,
so leading components in the limit admit exact lifts.
-/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Filter Matrix
open scoped Topology

noncomputable section

variable {r : ℕ} {N : Mat r} (D : Chains N) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)

private def cut (k : ℤ) := D.graded fun j => if k ≤ j then 1 else 0

private theorem cut_coord (k : ℤ) (s : D.Index) (v : Vec r) :
    D.B.coord s ((D.cut k).mulVec v) = if k ≤ D.grade s then D.B.coord s v else 0 := by
  simp only [cut,D.graded_coord,ite_mul,one_mul,zero_mul]

private theorem cut_limit {l : Filter ℕ} (hl : l ≤ atTop) {U : ℕ → Vec r} {u : Vec r}
    (hu : Tendsto U l (𝓝 u)) (k : ℤ) :
    Tendsto (fun n => (D.cut k).mulVec ((radius n:ℂ)^k • (D.change hr n).v.mulVec (U n)))
      l (𝓝 ((D.project k).mulVec u)) := by
  apply D.tendsto_coord
  intro s
  simp only [D.cut_coord,D.project_coord,map_smul,change,dilation,D.graded_coord,smul_eq_mul,
    ← mul_assoc,_root_.inv_zpow,← div_eq_mul_inv,← zpow_sub₀ (radius_ne _)]
  have hs := ((D.B.coord s).continuous_of_finiteDimensional.tendsto u).comp hu
  rcases lt_trichotomy (D.grade s) k with h|h|h
  · simp only [if_neg h.not_ge,if_neg h.ne]
    exact tendsto_const_nhds
  · simpa [h,Function.comp_def] using hs
  simpa only [if_pos h.le,if_neg h.ne',Function.comp_apply,zero_mul] using
    ((negative_power (sub_neg.mpr h)).mono_left hl).mul hs

theorem recovers {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) {U : ℕ → Vec r} {u : Vec r}
    (hu : Tendsto U l (𝓝 u)) (S : Submodule ℂ (Vec r))
    (he : ∀ᶠ n in l, (D.change hr n).v.mulVec (U n) ∈ S) (k : ℤ) :
    ∃ v ∈ S, D.Below k v ∧ (D.project k).mulVec v = (D.project k).mulVec u := by
  have hp : (D.project k).mulVec u ∈ S.map (D.cut k).mulVecLin := by
    refine (S.map (D.cut k).mulVecLin).closed_of_finiteDimensional.mem_of_tendsto (D.cut_limit hr hl hu k) ?_
    exact he.mono fun _ hn => ⟨_,S.smul_mem _ hn,rfl⟩
  obtain ⟨v,hv,he⟩ := hp
  change (D.cut k).mulVec v = (D.project k).mulVec u at he
  have hh (s) := congrArg (D.B.coord s) he
  simp only [D.cut_coord,D.project_coord] at hh
  refine ⟨v,hv,fun s hs => ?_,D.coord_ext fun s => ?_⟩
  · simpa only [if_pos hs.le,if_neg hs.ne'] using hh s
  rw [D.project_coord,D.project_coord]
  by_cases h : D.grade s = k
  · simpa only [if_pos h.ge,if_pos h] using hh s
  rw [if_neg h,if_neg h]

end
end ZilberPink.Coordinates.WeightEstimate.Chains
