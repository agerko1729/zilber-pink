import ZilberPink.CauchyJetShort
import Mathlib.Data.Nat.Log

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

def ShortTransport (P : Finset ℂ) (K : Set ℂ) (δ : ℝ) (m : ℕ) : Prop :=
  ∀ (n : ℕ) (M : Model P n) [ConnectedSpace M.Ω] (G : Type) [Group G] [Finite G]
    (D : Deck M G) (h : M.IsArithmetic) (A : Frame D h),
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
    (x y : M.Ω) (γ : Path x y), (M.π y).val ∈ K → (∀ t, dist (M.π (γ t)).val (M.π y).val ≤ δ) →
    ∀ d, ‖A.cauchyTransport ρ x y d (m*d) - 1‖ ≤ C*(1/2:ℝ)^d

def shortBase (δ : ℝ) := max 1 (max (8*δ) δ⁻¹)
def shortRatio (δ : ℝ) := 1 + Nat.clog 2 ⌈(2*shortBase δ)^4⌉₊

theorem shortRatio_pos (δ : ℝ) : 0 < shortRatio δ := by unfold shortRatio; omega

private theorem length_bound (δ : ℝ) {m : ℕ} (hm : shortRatio δ ≤ m) :
    (2*shortBase δ)^4*(1/2:ℝ)^m ≤ 1/2 := by
  let q := ⌈(2*shortBase δ)^4⌉₊
  have h : (2*shortBase δ)^4 ≤ (2:ℝ)^(Nat.clog 2 q) := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) q
  rw [one_div_pow,mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  calc
    _ ≤ (2:ℝ)^(Nat.clog 2 q)*2 := mul_le_mul_of_nonneg_right h (by norm_num)
    _ = (2:ℝ)^shortRatio δ := by rw [shortRatio,add_comm,pow_succ]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) hm

variable {K : Set ℂ} {δ : ℝ} {m : ℕ}

/-- A disk of radius 8δ about the projected endpoint contains the path.
Uniqueness of lifting puts both endpoints in one chart. -/
theorem ShortTransport.of_thickening (hK : IsCompact K) (hδ : 0 < δ)
    (hV : cthickening (8*δ) K ⊆ PathCover.punctured P) (hm : shortRatio δ ≤ m) :
    ShortTransport P K δ m := by
  intro n M _ G _ _ D h A
  obtain ⟨C,hC,H⟩ := A.short_transport hK.cthickening hV
  refine ⟨C,hC,fun I _ _ ρ x y γ hy hγ => ?_⟩
  let q := (M.π y).val
  have hv : closedBall q (8*δ) ⊆ cthickening (8*δ) K :=
    fun t ht => mem_cthickening_of_dist_le _ _ _ _ hy (mem_closedBall.mp ht)
  obtain ⟨T,hx,hy',hT⟩ := common_chart γ (by positivity : 0 < 4*δ)
    (by rw [show 2*(4*δ)=8*δ by ring]; exact hv.trans hV)
    (by rw [show (4*δ)/4=δ by ring]; exact hγ)
  refine H (shortBase δ) (le_max_left ..) m (length_bound δ hm) I ρ T x y
    hx hy' (4*δ) (by positivity) ?_ ?_ ?_ ?_
  · rw [show 2*(4*δ) = 8*δ by ring]
    exact (le_max_left ..).trans (le_max_right ..)
  · rw [show (4*δ)/4 = δ by ring]
    exact (le_max_right ..).trans (le_max_right ..)
  · simpa only [γ.source,dist_eq_norm,show (4*δ)/4 = δ by ring] using hγ 0
  exact subset_inter hT
    ((closedBall_subset_closedBall (by linarith : 4*δ ≤ 8*δ)).trans hv)

theorem ShortTransport.of_separation {s : ℝ} (hs : 0 < s) (hK : IsCompact K)
    (hP : ∀ y ∈ P, ∀ x ∈ K, s ≤ dist y x) (hm : shortRatio (s/16) ≤ m) :
    ShortTransport P K (s/16) m := by
  refine ShortTransport.of_thickening hK (by positivity) ?_ hm
  intro y hy hyP
  obtain ⟨x,hx,he⟩ := mem_thickening_iff.mp
    (cthickening_subset_thickening' hs (by linarith : 8*(s/16) < s) K hy)
  exact (hP y hyP x hx).not_gt he

theorem exists_shortTransport {s : ℝ} (hs : 0 < s) :
    ∃ (δ : ℝ) (m : ℕ), 0 < δ ∧ 0 < m ∧ ∀ (P : Finset ℂ) (K : Set ℂ), IsCompact K →
      (∀ y ∈ P, ∀ x ∈ K, s ≤ dist y x) → ShortTransport P K δ m :=
  ⟨s/16,shortRatio (s/16),by positivity,shortRatio_pos _,fun _ _ hK hP =>
    ShortTransport.of_separation hs hK hP le_rfl⟩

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
  let δ := s/8
  refine ⟨δ,shortRatio δ,by positivity,shortRatio_pos δ,?_⟩
  exact ShortTransport.of_thickening hK (by positivity : 0 < δ)
    (by rw [show 8*δ=s by dsimp [δ]; ring]; exact hV) le_rfl

end
end ZilberPink.ArithmeticFrame
