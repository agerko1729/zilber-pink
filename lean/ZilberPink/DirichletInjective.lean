import ZilberPink.DirichletMotion

/-!
# Injectivity near the central parameter on a compact region

Strict differentiability controls pairs approaching
the diagonal, and continuity separates the other pairs.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Set
open scoped Topology

variable {g : Point → ℂ} {t z : ℂ}

theorem MotionGerm.vertical (h : MotionGerm g t z) (a : ℂ) : fderiv ℝ g (t,z) (0,a) = a := by
  have hd := W_spa h.smooth (a,0)
  simp only [W,D,spa,Pi.add_apply,Pi.smul_apply,h.initial.fderiv_eq,fderiv_id,
    ContinuousLinearMap.id_apply,smul_zero,add_zero] at hd
  simpa only [show ((0,0) : Point) = 0 from rfl,map_zero,smul_zero,add_zero] using hd

theorem MotionGerm.local_inj (h : MotionGerm g t z) :
    ∀ᶠ x : ℂ × Point in 𝓝 (t,(z,z)), g (x.1,x.2.1) = g (x.1,x.2.2) → x.2.1 = x.2.2 := by
  have hs := (h.smooth.at.hasStrictFDerivAt (by simp)).isLittleO.bound (show (0:ℝ) < 1/2 by norm_num)
  let q : ℂ × Point → Point × Point := fun x => ((x.1,x.2.1),(x.1,x.2.2))
  have hq : ContinuousAt q (t,(z,z)) := by unfold q; fun_prop
  filter_upwards [hq.tendsto.eventually hs] with x hx he
  have hd : (x.1,x.2.1) - (x.1,x.2.2) = ((0:ℂ),x.2.1-x.2.2) := by simp
  change ‖g (x.1,x.2.1) - g (x.1,x.2.2) - fderiv ℝ g (t,z) ((x.1,x.2.1)-(x.1,x.2.2))‖ ≤
    1/2*‖(x.1,x.2.1)-(x.1,x.2.2)‖ at hx
  rw [he,sub_self,zero_sub,hd,h.vertical,norm_neg] at hx
  simp only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at hx
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hx]))

theorem injective_motion {K : Set ℂ} (hk : IsCompact K) (h : ∀ z ∈ K, MotionGerm g t z) :
    ∀ᶠ s in 𝓝 t, InjOn (fun y => g (s,y)) K := by
  have hh : ∀ᶠ s in 𝓝 t, ∀ x ∈ K ×ˢ K, g (s,x.1) = g (s,x.2) → x.1 = x.2 := by
    apply (hk.prod hk).eventually_forall_of_forall_eventually
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    by_cases he : x = y
    · subst y
      exact (h x hx).local_inj
    have ha : ContinuousAt (fun w : ℂ × Point => g (w.1,w.2.1)) (t,(x,y)) :=
      (h x hx).smooth.at.continuousAt.comp_of_eq (by fun_prop) rfl
    have hb : ContinuousAt (fun w : ℂ × Point => g (w.1,w.2.2)) (t,(x,y)) :=
      (h y hy).smooth.at.continuousAt.comp_of_eq (by fun_prop) rfl
    have hn : g (t,x) - g (t,y) ≠ 0 := sub_ne_zero.mpr (fun hp =>
      he ((h x hx).initial.eq_of_nhds.symm.trans (hp.trans (h y hy).initial.eq_of_nhds)))
    filter_upwards [(ha.sub hb).eventually_ne hn] with w hw heq
    exact (hw (sub_eq_zero.mpr heq)).elim
  exact hh.mono fun _ hs x hx y hy he => hs (x,y) ⟨hx,hy⟩ he

end ZilberPink.Energy.Dirichlet
