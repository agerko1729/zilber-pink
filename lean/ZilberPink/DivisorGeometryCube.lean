import ZilberPink.GenericFilter
import ZilberPink.CurveParameter
import ZilberPink.ABMLift

/-!
# Products of punctured unit disks

Exponential coordinates give translations indexed by integer
vectors. Simultaneous power substitutions carry the full
neighborhood filter of the origin onto itself.
-/

namespace ZilberPink.Coordinates.PuncturedCube

open Filter Set ComplexGerms
open scoped Topology

variable {d : ℕ}

def region (d : ℕ) : Set (Vec d) := {t | ∀ i, t i ≠ 0 ∧ ‖t i‖ < 1}

theorem isOpen_region : IsOpen (region d) := by
  unfold region
  rw [setOf_forall]
  exact isOpen_iInter_of_finite fun i =>
    (isOpen_ne_fun (continuous_apply i) continuous_const).inter (isOpen_lt (continuous_apply i).norm continuous_const)

theorem generic_region : region d ∈ generic 0 := by
  apply eventually_all.mpr
  intro i
  let e := fun t : Vec d => t i
  have ha : AnalyticOnNhd ℂ e univ := fun _ _ => analyticAt_pi_iff.mp analyticAt_id i
  have hn : ∃ᶠ y in 𝓝 0, e y ≠ 0 := by
    by_contra! h
    have he : e 1 = 0 := ha.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (mem_univ _) h (mem_univ 1)
    exact one_ne_zero he
  have hl : ∀ᶠ t in 𝓝 (0 : Vec d), ‖e t‖ < 1 :=
    (ha 0 (mem_univ _)).continuousAt.norm.eventually_lt continuousAt_const (show ‖e 0‖ < 1 by simp [e])
  exact ⟨e,ha _ (mem_univ _),hn,hl.mono fun _ h h' => ⟨h',h⟩⟩

def power (m : ℕ) (t : Vec d) : Vec d := fun i => t i ^ m

theorem power_mem {m : ℕ} (hm : 0 < m) {t : Vec d} (ht : t ∈ region d) : power m t ∈ region d := by
  intro i
  refine ⟨pow_ne_zero _ (ht i).1,?_⟩
  rw [power,norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (ht i).2 hm.ne'

theorem analyticAt_power (m : ℕ) (t : Vec d) : AnalyticAt ℂ (power m) t :=
  analyticAt_pi_iff.mpr fun i => (analyticAt_pi_iff.mp analyticAt_id i).pow m

theorem map_nhds_power {m : ℕ} (hm : 0 < m) : map (power m) (𝓝 (0 : Vec d)) = 𝓝 0 := by
  have he : map (fun t : ℂ => t ^ m) (𝓝 0) = 𝓝 0 :=
    map_nhds_parameter hm (p := id) analyticAt_id rfl (by simp)
  change map (Pi.map (fun _ : Fin d => fun t : ℂ => t ^ m)) (𝓝 0) = _
  simp only [nhds_pi,Pi.zero_apply,map_piMap_pi_finite,he]

def logRegion (d : ℕ) : Set (Vec d) := {t | ∀ i, (t i).re < 0}

theorem isOpen_logRegion : IsOpen (logRegion d) := by
  unfold logRegion
  rw [setOf_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (Complex.continuous_re.comp (continuous_apply i)) continuous_const

instance : LocPathConnectedSpace (logRegion d) := isOpen_logRegion.locPathConnectedSpace

def base (d : ℕ) : logRegion d := ⟨-1,by intro i; simp⟩

instance : ContractibleSpace (logRegion d) := by
  have h : Convex ℝ (logRegion d) := fun _ hx _ hy _ _ ha hb he i =>
    (convex_halfSpace_re_lt 0) (hx i) (hy i) ha hb he
  exact h.contractibleSpace ⟨_,(base d).property⟩

noncomputable def exp (u : Vec d) : Vec d := fun i => Complex.exp (u i)

theorem continuous_exp : Continuous (exp (d := d)) := continuous_pi fun i => Complex.continuous_exp.comp (continuous_apply i)

theorem exp_mem {u : Vec d} : exp u ∈ region d ↔ u ∈ logRegion d := by
  simp [region,logRegion,exp,Complex.norm_exp]

noncomputable def delta (a : Fin d → ℤ) : Vec d := fun i => a i * (2 * (Real.pi : ℂ) * Complex.I)

private theorem shift_mem (a : Fin d → ℤ) (u : logRegion d) : u.val + delta a ∈ logRegion d := by
  intro i
  simpa [delta,Complex.mul_re] using u.property i

noncomputable def shift (a : Fin d → ℤ) : C(logRegion d,logRegion d) where
  toFun u := ⟨u.val + delta a,shift_mem a u⟩
  continuous_toFun := (continuous_subtype_val.add continuous_const).subtype_mk _

theorem shift_zero (u : logRegion d) : shift 0 u = u := by
  apply Subtype.ext
  change u.val + delta 0 = u.val
  ext i
  simp [delta]

theorem shift_add (a b : Fin d → ℤ) (u : logRegion d) : shift (a+b) u = shift a (shift b u) := by
  apply Subtype.ext
  change u.val + delta (a+b) = (u.val + delta b) + delta a
  ext i
  simp only [Pi.add_apply,delta,Int.cast_add]
  ring

theorem exp_shift (a : Fin d → ℤ) (u : logRegion d) : exp (shift a u).val = exp u.val :=
  funext fun i => Complex.exp_eq_exp_iff_exists_int.mpr ⟨a i,rfl⟩

theorem exists_shift {v u : Vec d} (h : exp v = exp u) : ∃ a, v = u + delta a := by
  choose a ha using fun i => Complex.exp_eq_exp_iff_exists_int.mp (congrFun h i)
  exact ⟨a,funext ha⟩

noncomputable def scale (m : ℕ) (t : Vec d) : Vec d := fun i => (m : ℂ) * t i

theorem exp_scale (m : ℕ) (t : Vec d) : exp (scale m t) = power m (exp t) :=
  funext fun _ => Complex.exp_nat_mul _ _

theorem scale_delta (m : ℕ) (t : Vec d) (a : Fin d → ℤ) : scale m (t + delta a) = scale m t + delta (m • a) := by
  ext i
  simp only [scale,delta,Pi.add_apply,Pi.smul_apply]
  simp only [nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
  ring

end ZilberPink.Coordinates.PuncturedCube
