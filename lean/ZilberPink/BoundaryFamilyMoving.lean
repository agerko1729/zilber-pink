import ZilberPink.BoundaryFamilyLink
import ZilberPink.BoundaryFamilyPuncture

/-! Moving finite punctures and the fixed end at infinity. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Set Coordinates PlaneVariation PathCover
open scoped Topology
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {H : Data E r} {s : E}

structure Motion (H : Data E r) (s : E) (P : Finset ℂ) where
  pos : {u // u ∈ P} → E → ℂ
  init : ∀ i, pos i s = i.val
  analytic : ∀ i, AnalyticAt ℂ (pos i) s
  domain : ∀ᶠ y in 𝓝 s, ∀ z, z ∈ H.D y ↔ ∀ i, pos i y ≠ z

variable (U : Motion H s P)

def Motion.chart (p : Pole P) (y : E) (z : ℂ) :=
  match p with
  | none => (p.scale*z)⁻¹
  | some i => U.pos i y + p.scale*z

theorem Motion.center (p : Pole P) : U.chart p s = axis p := by
  funext t
  cases p <;> simp [chart,axis,Pole.back,U.init]

theorem Motion.endMap (p : Pole P) : H.EndMap s (U.chart p) := by
  have hd := (continuous_snd.tendsto ((0:ℂ),s)).eventually U.domain
  cases p with
  | none =>
    let v : Pole P := none
    have hh (i) : ∀ᶠ t in 𝓝 ((0:ℂ),s), U.pos i t.2 * (v.scale*t.1) ≠ 1 := by
      have hc : ContinuousAt (fun t : ℂ × E => U.pos i t.2 * (v.scale*t.1)) (0,s) :=
        ((U.analytic i).continuousAt.comp continuousAt_snd).mul (continuousAt_const.mul continuousAt_fst)
      exact hc.eventually_ne (by simp)
    filter_upwards [hd,eventually_all.mpr hh] with t hd hh hn
    have he := mul_ne_zero v.scale_ne hn
    refine ⟨(analyticAt_const.fun_mul analyticAt_snd).inv he,(hd _).mpr fun i hi => hh i ?_⟩
    rw [hi]
    exact inv_mul_cancel₀ he
  | some i =>
    let v : Pole P := some i
    have hh (j) : ∀ᶠ t in 𝓝 ((0:ℂ),s), t.1 ≠ 0 → U.pos j t.2 ≠ U.chart v t.2 t.1 := by
      by_cases h : j = i
      · subst j
        exact Eventually.of_forall fun t hn ht => mul_ne_zero v.scale_ne hn (add_eq_left.mp ht.symm)
      have hc : ContinuousAt (fun t : ℂ × E => U.pos j t.2 - U.chart v t.2 t.1) (0,s) :=
        ((U.analytic j).continuousAt.comp continuousAt_snd).sub
          (((U.analytic i).continuousAt.comp continuousAt_snd).add (continuousAt_const.mul continuousAt_fst))
      have hn : U.pos j s - U.chart v s 0 ≠ 0 := by
        simp only [v,chart,mul_zero,add_zero,U.init]
        exact sub_ne_zero.mpr (fun he => h (Subtype.ext he))
      exact (hc.eventually_ne hn).mono fun _ ht _ => sub_ne_zero.mp ht
    filter_upwards [hd,eventually_all.mpr hh,(continuous_snd.tendsto ((0:ℂ),s)).eventually (U.analytic i).eventually_analyticAt]
      with t hd hh ha hn
    exact ⟨(ha.comp_of_eq analyticAt_fst rfl).add (analyticAt_const.fun_mul analyticAt_snd),(hd _).mpr fun j => hh j hn⟩

theorem Motion.exists_links (hr : H.Regular s) [PathConnectedSpace (H.D s)] {Γ : Subgroup (RationalChange r)}
    (h : ∀ᶠ y in 𝓝 s, Returns (H.D y) (H.coeff y) H.x (H.L y) Γ) :
    ∃ T : Pole P → ℂ × E → Mat r, ∀ p, H.Link s (U.chart p) (T p) :=
  Classical.axiomOfChoice (fun p => hr.exists_link (U.endMap p) h)

theorem Motion.global {B : E → ℂ → Prop}
    (hi : ∀ z ∉ P, ∀ᶠ t in 𝓝 (s,z), t.2 ∈ H.D t.1 → B t.1 t.2)
    (he : ∀ p : Pole P, ∀ᶠ t in 𝓝 ((0:ℂ),s), t.1 ≠ 0 → U.chart p t.2 t.1 ∈ H.D t.2 →
      B t.2 (U.chart p t.2 t.1)) :
    ∀ᶠ y in 𝓝 s, ∀ z ∈ H.D y, B y z := by
  have hc (z : ℂ) : ∀ᶠ t in 𝓝 (s,z), t.2 ∈ H.D t.1 → B t.1 t.2 := by
    by_cases h : z ∈ P
    swap
    · exact hi z h
    let i : {u // u ∈ P} := ⟨z,h⟩
    let p : Pole P := some i
    let a := fun t : E × ℂ => (t.2-U.pos i t.1) / p.scale
    have ha : ContinuousAt a (s,z) :=
      (continuousAt_snd.sub ((U.analytic i).continuousAt.comp continuousAt_fst)).div_const _
    have hz : a (s,z) = 0 := by simp [a,U.init,i]
    have ht : Tendsto (fun t => (a t,t.1)) (𝓝 (s,z)) (𝓝 (0,s)) := by
      simpa only [hz] using (ha.prodMk continuousAt_fst).tendsto
    filter_upwards [ht.eventually (he p),(continuous_fst.tendsto (s,z)).eventually U.domain] with t ht hd hn
    have hh : a t ≠ 0 := div_ne_zero (sub_ne_zero.mpr (((hd _).mp hn i).symm)) p.scale_ne
    have hv : U.chart p t.1 (a t) = t.2 := by
      change U.pos i t.1 + p.scale * ((t.2 - U.pos i t.1)/p.scale) = t.2
      rw [mul_div_cancel₀ _ p.scale_ne]
      abel
    rw [hv] at ht
    exact ht hh hn
  let p : Pole P := none
  obtain ⟨X,hX,Y,hY,hp⟩ := mem_nhds_prod_iff.mp (he p)
  obtain ⟨a,ha,hh⟩ := Metric.mem_nhds_iff.mp hX
  let R := (a*‖p.scale‖)⁻¹
  have hR : 0 < R := inv_pos.mpr (mul_pos ha (norm_pos_iff.mpr p.scale_ne))
  have hk : ∀ᶠ y in 𝓝 s, ∀ z ∈ Metric.closedBall 0 R, z ∈ H.D y → B y z :=
    (isCompact_closedBall _ _).eventually_forall_of_forall_eventually (fun z _ => hc z)
  filter_upwards [hk,hY] with y hy hv z hz
  by_cases h : ‖z‖ ≤ R
  · exact hy z (mem_closedBall_zero_iff.mpr h) hz
  have ht := lt_of_not_ge h
  have hn := norm_pos_iff.mp (hR.trans ht)
  let t := z⁻¹ / p.scale
  have hd : t ≠ 0 := div_ne_zero (inv_ne_zero hn) p.scale_ne
  have ha' : t ∈ X := by
    apply hh
    rw [mem_ball_zero_iff,show t = _ from rfl,norm_div,norm_inv,div_lt_iff₀ (norm_pos_iff.mpr p.scale_ne)]
    exact (inv_lt_comm₀ (hR.trans ht) (mul_pos ha (norm_pos_iff.mpr p.scale_ne))).mpr ht
  have hu : U.chart p y t = z := by
    change (p.scale * (z⁻¹ / p.scale))⁻¹ = z
    rw [mul_div_cancel₀ _ p.scale_ne,inv_inv]
  have he := hp (show (t,y) ∈ X ×ˢ Y from ⟨ha',hv⟩) hd
  rw [hu] at he
  exact he hz

end
end ZilberPink.Fuchsian.BoundaryFamily
