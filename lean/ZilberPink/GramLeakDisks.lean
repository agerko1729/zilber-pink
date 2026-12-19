import ZilberPink.CauchyGateCompactGrowth

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open Metric FrameTaylor CauchyJet RiemannCover CauchyGate
open scoped Matrix.Norms.L2Operator
variable {P : Finset ℂ} {K : Set ℂ}

/-- The Taylor arrays have bounded analytic representatives on
disks of a common radius. The radius precedes even the choice of
the cover. -/
theorem matrix_disks (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ 2*r ≤ ε ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : ArithmeticFrame.Deck M G) (h : M.IsArithmetic) (A : ArithmeticFrame.Frame D h),
      ∃ B : ℝ, 1 ≤ B ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
        (z : M.Ω), (M.π z).val ∈ K → ∀ b : Bool,
        ∃ F : ℂ → Matrix I I ℂ, MatrixDisk F r B ∧ jets F = A.jet ρ z b := by
  obtain ⟨s,hs,hU⟩ := hK.exists_cthickening_subset_open (PathCover.isOpen_punctured P) hP
  let r := min s ε / 2
  have hr : 0 < r := by unfold r;positivity
  have hsmall : r < s := by unfold r;linarith [min_le_left s ε]
  refine ⟨r,hr,by unfold r;linarith [min_le_right s ε],fun n M _ G _ _ D h A => ?_⟩
  obtain ⟨B,hB⟩ := A.bounded_registers hK.cthickening hU
  refine ⟨max 1 B,le_max_left ..,fun I _ _ ρ z hz b => ?_⟩
  let Q : Energy.Disk := ⟨(M.π z).val,s,hs⟩
  have hV : closedBall (M.π z).val s ⊆ cthickening s K :=
    fun t ht => mem_cthickening_of_dist_le _ _ _ _ hz (mem_closedBall.mp ht)
  obtain ⟨L,hL⟩ := Energy.exists_diskLift M.S.cover (D := Q) (hV.trans hU) (p := z) rfl
  let T := L.chart M.S.cover
  have hz' : z ∈ T.region := ⟨_,mem_ball_self hs,hL⟩
  have ht (t : ℂ) (hu : ‖t‖ ≤ r) : (M.π z).val+t ∈ T.domain := by
    change dist ((M.π z).val+t) (M.π z).val < s
    rw [dist_eq_norm,add_sub_cancel_left]
    exact hu.trans_lt hsmall
  refine ⟨A.localMatrix ρ T (M.π z).val b,⟨fun t hu => A.localMatrix_analytic ρ T _ b t (ht t hu),?_⟩,
    funext fun k => funext fun i => funext fun j => A.localMatrix_coeff ρ T z hz' b i j k⟩
  intro t hu
  have he : (M.π (T.lift ((M.π z).val+t))).val = (M.π z).val+t := T.proj _ (ht t hu)
  have hb := hB I ρ (T.lift ((M.π z).val+t)) (he.symm ▸ hV (ball_subset_closedBall (ht t hu)))
  cases b
  · exact hb.2.trans (le_max_right ..)
  · exact hb.1.trans (le_max_right ..)

end
end ZilberPink.GramLeak
