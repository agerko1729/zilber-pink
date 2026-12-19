import ZilberPink.CauchyJetShort

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open Metric RiemannCover CauchyJet
open scoped Matrix.Norms.L2Operator
variable {P : Finset ℂ} {n : ℕ} {M : Model P n}

private theorem common_chart {x y : M.Ω} (γ : Path x y) {r : ℝ} (hr : 0 < r)
    (hb : closedBall (M.π y).val (2*r) ⊆ PathCover.punctured P)
    (hγ : ∀ t, dist (M.π (γ t)).val (M.π y).val ≤ r/4) :
    ∃ T : Energy.PlaneChart M.S.A.proj, x ∈ T.region ∧ y ∈ T.region ∧
      closedBall (M.π y).val r ⊆ T.domain := by
  let D : Energy.Disk := ⟨(M.π y).val,2*r,by linarith⟩
  obtain ⟨L,hL⟩ := Energy.exists_diskLift M.S.cover (D := D) hb (p := y) rfl
  let T := L.chart M.S.cover
  have hm (t) : (M.π (γ t)).val ∈ T.domain := lt_of_le_of_lt (hγ t) (by linarith : r/4 < 2*r)
  have hc : Continuous (fun t => T.lift (M.π (γ t)).val) :=
    T.cont.comp ((continuous_subtype_val.comp M.S.cover.continuous).comp γ.continuous)
  have he : (fun t => T.lift (M.π (γ t)).val) = γ := M.S.cover.eq_of_comp_eq hc γ.continuous
    (funext fun t => Subtype.ext (T.proj _ (hm t))) 1 (by rw [γ.target];exact hL)
  have hmem (t) : γ t ∈ T.region := ⟨_,hm t,congrFun he t⟩
  exact ⟨T,γ.source ▸ hmem 0,γ.target ▸ hmem 1,closedBall_subset_ball (by linarith : r < 2*r)⟩

/-- The projected path radius and the length ratio are selected before
the covering, frame or register. Only the error prefactor may depend
on the covering and frame. -/
theorem uniform_short_paths {K : Set ℂ} (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) :
    ∃ (δ : ℝ) (m : ℕ), 0 < δ ∧ 0 < m ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : Deck M G) (h : M.IsArithmetic) (A : Frame D h),
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
        (x y : M.Ω) (γ : Path x y), (M.π y).val ∈ K → (∀ t, dist (M.π (γ t)).val (M.π y).val ≤ δ) →
        ∀ d, ‖A.cauchyTransport ρ x y d (m*d) - 1‖ ≤ C*(1/2:ℝ)^d := by
  obtain ⟨s,hs,hV⟩ := hK.exists_cthickening_subset_open (PathCover.isOpen_punctured P) hP
  let r := s/2
  have hr : 0 < r := half_pos hs
  let R := max 1 (max (2*r) (r/4)⁻¹)
  obtain ⟨m,hm,hb⟩ := exists_length R
  refine ⟨r/4,m,by positivity,hm,fun n M _ G _ _ D h A => ?_⟩
  obtain ⟨C,hC,hA⟩ := A.short_transport hK.cthickening hV
  refine ⟨C,hC,fun I _ _ ρ x y γ hy hγ => ?_⟩
  have hu : closedBall (M.π y).val (2*r) ⊆ cthickening s K :=
    fun t ht => mem_cthickening_of_dist_le _ _ _ _ hy ((mem_closedBall.mp ht).trans (by dsimp [r];linarith))
  obtain ⟨T,hx,hy,hT⟩ := common_chart γ hr (hu.trans hV) hγ
  have hp := hγ 0
  rw [γ.source,dist_eq_norm] at hp
  exact hA R (le_max_left ..) m hb I ρ T x y hx hy r hr ((le_max_left ..).trans (le_max_right ..))
    ((le_max_right ..).trans (le_max_right ..)) hp
    (subset_inter hT ((closedBall_subset_closedBall (by linarith)).trans hu))

end
end ZilberPink.ArithmeticFrame
