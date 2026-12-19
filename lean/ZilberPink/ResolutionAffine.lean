import ZilberPink.ProjectiveAnalyticCone
import ZilberPink.ABOChart

/-!
# Limits of affine coordinates on a locally closed projective model
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Metric ComplexGerms
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

theorem exists_chart_limit (F : Ultrafilter X) :
    ∃ (j : Fin n) (v : Vec n), (∀ᶠ x in (F : Filter X), M.rep x j ≠ 0) ∧
      Tendsto (M.chart j) (F : Filter X) (𝓝 v) := by
  have h (x : X) : ∃ j, M.rep x j ≠ 0 ∧ M.chart j x ∈ closedBall 0 1 := by
    obtain ⟨i,hi⟩ : ∃ i, M.rep x i ≠ 0 := by
      by_contra! hn
      exact M.nonzero x (funext hn)
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun j => ‖M.rep x j‖) ⟨i,Finset.mem_univ _⟩
    have hp := (norm_pos_iff.mpr hi).trans_le (hj i (Finset.mem_univ _))
    refine ⟨j,norm_pos_iff.mp hp,mem_closedBall_zero_iff.mpr ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun l => ?_)⟩
    rw [chart,norm_div,div_le_one hp]
    exact hj _ (Finset.mem_univ _)
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall (f := (F : Filter X)) h)
  obtain ⟨x,_,hx⟩ := (isCompact_closedBall (0 : Vec n) 1).ultrafilter_le_nhds (F.map (M.chart j))
    (le_principal_iff.mpr (hj.mono fun _ h => h.2))
  exact ⟨j,x,hj.mono fun _ h => h.1,hx⟩

theorem exists_affinePiece_difference [IrreducibleSpace X] (j : Fin n) (x : Vec n) :
    ∃ S T : Set (Vec n), ZerosAt S x ∧ ZerosAt T x ∧ M.affinePiece j (whole X) = S \ T := by
  obtain ⟨C,D,hC,hD,he⟩ := M.locallyClosed
  let S := {w : Vec n | w j - 1 = 0} ∩ C
  have hs : ZerosAt S x :=
    (ZerosAt.zero ((analyticAt_pi_iff.mp analyticAt_id j).fun_sub analyticAt_const)).inter (hC.zerosAt x)
  refine ⟨S,D,hs,hD.zerosAt x,?_⟩
  ext w
  constructor
  · rintro ⟨y,_,hj,rfl⟩
    have hy := (he _ (M.nonzero y)).mpr ⟨y,1,one_ne_zero,(one_smul _ _).symm⟩
    exact ⟨⟨by simp [chart,hj],(M.cone_chart hj hC).mp hy.1⟩,mt (M.cone_chart hj hD).mpr hy.2⟩
  rintro ⟨⟨hw,hc⟩,hd⟩
  have hwj : w j = 1 := sub_eq_zero.mp hw
  have hn : w ≠ 0 := fun h => zero_ne_one ((congrFun h j).symm.trans hwj)
  obtain ⟨y,a,ha,hy⟩ := (he w hn).mp ⟨hc,hd⟩
  have hj : a * M.rep y j = 1 := (congrFun hy j).symm.trans hwj
  refine ⟨y,mem_univ _,right_ne_zero_of_mul (hj.trans_ne one_ne_zero),funext fun i => ?_⟩
  calc
    M.chart j y i = w i / w j := by rw [hy]; exact (mul_div_mul_left _ _ ha).symm
    _ = w i := by rw [hwj,div_one]

end
end ZilberPink.Coordinates.ProjectiveModel
