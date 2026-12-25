import ZilberPink.CauchyGateLocalGrowth
import ZilberPink.CauchyJetShort

namespace ZilberPink.CauchyGate

open Set Function Filter
open scoped Topology
noncomputable section

open Metric FrameTaylor CauchyJet RiemannCover ArithmeticFrame
open scoped Matrix.Norms.L2Operator
variable {P : Finset ℂ} {K : Set ℂ}

/-- Uniform growth of single-step transports in the two truncation lengths. -/
def TransportGrowth (P : Finset ℂ) (K : Set ℂ) (R : ℝ) : Prop :=
  ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
     (D : Deck M G) (h : M.IsArithmetic) (A : Frame D h),
   ∃ B : ℝ, 1 ≤ B ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
     (x y : M.Ω), (M.π x).val ∈ K → (M.π y).val ∈ K → ∀ d l,
     ‖A.cauchyTransport ρ x y d l‖ ≤ B*R^(4*d+2*l)

/-- Keep the dependence on the radius of a puncture-free thickening
and the diameter of the center set explicit. -/
theorem thickening_growth (hK : IsCompact K) {s R : ℝ} (hs : 0 < s)
    (hU : cthickening s K ⊆ PathCover.punctured P) (hR : 1 ≤ R)
    (hi : (s/2)⁻¹ ≤ R) (hd : diam K + s/2 ≤ R) : TransportGrowth P K (2*R) := by
  let r := s/2
  have hr : 0 < r := half_pos hs
  intro n M _ G _ _ D h A
  obtain ⟨B,hB⟩ := A.bounded_registers hK.cthickening hU
  refine ⟨1+B^2,le_add_of_nonneg_right (sq_nonneg _),fun I _ _ ρ x y hx hy d l => ?_⟩
  have hbnd (z : M.Ω) (hz : (M.π z).val ∈ K) (b : Bool) :
      ∃ F : ℂ → Matrix I I ℂ, MatrixDisk F r B ∧ jets F = A.jet ρ z b := by
    let Q : Energy.Disk := ⟨(M.π z).val,s,hs⟩
    have hV : closedBall (M.π z).val s ⊆ cthickening s K :=
      fun t ht => mem_cthickening_of_dist_le _ _ _ _ hz (mem_closedBall.mp ht)
    obtain ⟨L,hL⟩ := Energy.exists_diskLift M.S.cover (D := Q) (hV.trans hU) (p := z) rfl
    let T := L.chart M.S.cover
    have hz' : z ∈ T.region := ⟨_,mem_ball_self hs,hL⟩
    have ht (t : ℂ) (hu : ‖t‖ ≤ r) : (M.π z).val+t ∈ T.domain := by
      change dist ((M.π z).val+t) (M.π z).val < s
      rw [dist_eq_norm,add_sub_cancel_left]
      exact hu.trans_lt (half_lt_self hs)
    refine ⟨A.localMatrix ρ T (M.π z).val b,⟨fun t hu => A.localMatrix_analytic ρ T _ b t (ht t hu),?_⟩,
      funext fun k => funext fun i => funext fun j => A.localMatrix_coeff ρ T z hz' b i j k⟩
    intro t hu
    have he : (M.π (T.lift ((M.π z).val+t))).val = (M.π z).val+t := T.proj _ (ht t hu)
    have hb := hB I ρ (T.lift ((M.π z).val+t)) (he.symm ▸ hV (ball_subset_closedBall (ht t hu)))
    cases b
    · exact hb.2
    · exact hb.1
  obtain ⟨F,hF,heF⟩ := hbnd x hx false
  obtain ⟨H,hH,heH⟩ := hbnd y hy true
  have hp : ‖(M.π x).val-(M.π y).val‖+r ≤ R := by
    rw [← dist_eq_norm]
    refine le_trans ?_ hd
    exact add_le_add (dist_le_diam_of_mem hK.isBounded hx hy) le_rfl
  unfold Frame.cauchyTransport
  rw [← heF,← heH]
  exact (transport_bound hF hH hr hR hi hp d l).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity))

/-- An explicit exponential base in terms of the centers and their
inverse distances from the punctures. -/
theorem separated_growth (hK : IsCompact K) {Z : ℝ} (hZ : 1 ≤ Z)
    (ht : ∀ x ∈ K, ‖x‖ ≤ Z) (hp : ∀ y ∈ P, ∀ x ∈ K, Z⁻¹ ≤ dist y x) :
    TransportGrowth P K (8*Z) := by
  have hz : 0 < Z := zero_lt_one.trans_le hZ
  let s := Z⁻¹/2
  have hs : 0 < s := half_pos (inv_pos.mpr hz)
  have hU : cthickening s K ⊆ PathCover.punctured P := by
    intro y hy hyP
    have h := cthickening_subset_thickening' (inv_pos.mpr hz) (half_lt_self (inv_pos.mpr hz)) K hy
    obtain ⟨x,hx,he⟩ := mem_thickening_iff.mp h
    exact (hp y hyP x hx).not_gt he
  have hd : diam K ≤ 2*Z := by
    apply diam_le_of_forall_dist_le (by positivity)
    intro x hx y hy
    rw [dist_eq_norm,two_mul]
    exact (norm_sub_le ..).trans (add_le_add (ht x hx) (ht y hy))
  rw [show 8*Z = 2*(4*Z) by ring]
  apply thickening_growth hK hs hU (by linarith)
  · dsimp [s]
    field_simp
    norm_num
  have he : Z⁻¹ ≤ 1 := (inv_le_one₀ hz).mpr hZ
  dsimp [s]
  linarith

/-- The exponential rate is fixed before the covering and the frame.
The points can be on different lifts, over arbitrary parameters in K. -/
theorem uniform_growth (hK : IsCompact K) (hP : K ⊆ PathCover.punctured P) :
    ∃ R : ℝ, 1 ≤ R ∧
      ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
        (D : Deck M G) (h : M.IsArithmetic) (A : Frame D h),
      ∃ B : ℝ, 1 ≤ B ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
        (x y : M.Ω), (M.π x).val ∈ K → (M.π y).val ∈ K → ∀ d l,
        ‖A.cauchyTransport ρ x y d l‖ ≤ B*R^(4*d+2*l) := by
  obtain ⟨s,hs,hU⟩ := hK.exists_cthickening_subset_open (PathCover.isOpen_punctured P) hP
  let r := s/2
  have hr : 0 < r := half_pos hs
  let R := max 1 (max r⁻¹ (diam K+r))
  have hR : 1 ≤ R := le_max_left ..
  exact ⟨2*R,by linarith,thickening_growth hK hs hU hR
    ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..))⟩

end
end ZilberPink.CauchyGate
