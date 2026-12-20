import ZilberPink.PointExcessSets

/-!
# A threshold for the loss of orbit dimension
-/

namespace ZilberPink.Coordinates.PointExcess

open Set Filter
open scoped Topology
noncomputable section

/-- On each ray the threshold leaves arbitrarily much of the
linear excess produced by the factors of a power. -/
def SmallOnRays (f : ℕ → ℕ) : Prop :=
  ∀ a b : ℕ, ∃ n : ℕ, f (n * a) + b < n

theorem smallOnRays_const (k : ℕ) : SmallOnRays (fun _ => k) :=
  fun _ b => ⟨k + b + 1,Nat.lt_succ_self _⟩

theorem smallOnRays_sqrt : SmallOnRays Nat.sqrt := by
  intro a b
  let m := a + b + 1
  have h : Nat.sqrt (4*m*a) < 2*m := Nat.sqrt_lt.mpr (by dsimp only [m];nlinarith)
  exact ⟨4*m,by omega⟩

theorem smallOnRays_of_limit {f : ℕ → ℕ}
    (h : Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (𝓝 0)) : SmallOnRays f := by
  intro a b
  by_cases ha : a = 0
  · subst a
    exact ⟨f 0 + b + 1,by simp⟩
  have ha' : 0 < (a:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ha
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h.eventually (gt_mem_nhds (show 0 < 1 / (2 * (a:ℝ)) by positivity)))
  let n := N + 2*b + 1
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht := hN (n*a) ((show N ≤ n by omega).trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero ha)))
  simp only [Nat.cast_mul] at ht
  have hk : 2 * (f (n*a):ℝ) < n := by
    have hh := (div_lt_div_iff₀ (mul_pos hn ha') (by positivity : 0 < 2*(a:ℝ))).mp ht
    nlinarith
  have hh : 2 * f (n*a) < n := by exact_mod_cast hk
  exact ⟨n,by omega⟩

variable {B : ModelObj} {r : ℕ}

/-- In the arithmetic test only the whole base is used. -/
def Input (arith : Prop) (V : Variation B.M r) (Y : Subvariety B.X) : Prop :=
  V.data.p (whole B.X) = sdim (whole B.X) ∧ V.data.p Y = sdim Y ∧ (arith → Y = whole B.X)

def threshold (f : ℕ → ℕ) (B : ModelObj) (r : ℕ) : ℤ := f ((sdim (whole B.X)).toNat + r) + 1

def NonDense (arith : Prop) (f : ℕ → ℕ) (_ : B.M.StableOverAlgebraics) (V : Variation B.M r) : Prop :=
  ∀ Y, Input arith V Y → ¬ Dense arith V Y (threshold f B r)

def Test (arith : Prop) (f : ℕ → ℕ) : Prop :=
  CMSweep.MovingComparison (NonDense arith f)

theorem Dense.ranks {arith : Prop} {V : Variation B.M r} {Y : Subvariety B.X} (h : Dense arith V Y 1) :
    4 ≤ r ∧ 0 < sdim (whole B.X) ∧ 2 ≤ V.data.a (whole B.X) := by
  obtain ⟨x,hx,_,ht⟩ := h.nonempty
  have hd : 0 < sdim Y := by
    have hn : point x ≠ Y := by
      intro he
      rw [← he,V.source_defect_point] at ht
      omega
    have hl := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (show point x ≤ Y from singleton_subset_iff.mpr hx) hn)
    rwa [B.point_dim] at hl
  have ha : 2 ≤ V.data.a (whole B.X) := by
    have hh := V.domain_mono (le_whole Y)
    have hy := V.period_le_domain (point x)
    have hk : 0 ≤ V.data.p (point x) := Int.natCast_nonneg _
    rw [V.domain_point] at hy
    rw [Variation.source_defect_sdim] at ht
    omega
  refine ⟨?_,hd.trans_le ((sdim_strictMono B.smooth.1).monotone (le_whole Y)),ha⟩
  by_contra! hr
  have hh := V.domain_le_one_low_rank (by omega) (whole B.X)
  omega

end
end ZilberPink.Coordinates.PointExcess
