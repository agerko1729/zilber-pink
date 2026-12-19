import ZilberPink.JointDiskShift
import ZilberPink.CollisionBranch

/-! # The ordinary points of a family of logarithmic pencils -/

namespace ZilberPink.Coordinates.WeightEstimate.Pencils

open HodgeMinors Matrix NormedSpace Filter PuncturedLine
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : E → ℂ → Mat r} {N : Mat r}

def disk (H : E → ℂ → Mat r) (x : ℂ × E) := H x.2 (logCoord x.1)
def twist (N : Mat r) (x : ℂ × E) := phase N (-logCoord x.1)

/-- The filtration is jointly holomorphic on the upper half-plane
times a neighborhood of the ordinary parameters. -/
def Joint (a : Fin r → ℤ) (H : E → ℂ → Mat r) : Prop :=
  ∀ᶠ y in 𝓝 (0:E), ∀ z : ℂ, 0 < z.im → ∃ F : ℂ × E → Mat r, AnalyticAt ℂ F (z,y) ∧
    ∀ᶠ x in 𝓝 (z,y), (F x).det ≠ 0 ∧ ∀ p, step a (F x) p = step a (H x.2 x.1) p

theorem ordinary (h : Pencils w a Q H N) (ha : Joint a H) :
    ∀ᶠ x in 𝓝 (0:ℂ × E), x.1 ≠ 0 → Polarized w a Q (disk H x) ∧ (twist N x).det ≠ 0 ∧
      Relative.JointBranch w a Q (disk H) (twist N) x := by
  have ht : ∀ᶠ x in 𝓝 (0:ℂ × E), ‖x.1‖ < 1 := continuousAt_fst.norm.eventually_lt continuousAt_const (by simp)
  have hy : Tendsto (Prod.snd : ℂ × E → E) (𝓝 0) (𝓝 0) := continuousAt_snd
  filter_upwards [ht,hy.eventually h.shift.eventually_nhds,hy.eventually ha] with x ht hh ha hx
  have hb : 0 < (logCoord x.1).im := upper_of_exp (by rwa [exp_turn_logCoord hx])
  refine ⟨(hh.self_of_nhds.horizontal _ hb).1,phase_det _ _,?_⟩
  obtain ⟨g,hg,hg'⟩ := branch_parameter hx ht
  let f := fun y : ℂ × E => (g y.1,y.2)
  have hf : AnalyticAt ℂ f x := (hg.comp analyticAt_fst).prod analyticAt_snd
  obtain ⟨F,hF,hF'⟩ := ha (g x.1) hg'.self_of_nhds.2.1
  refine ⟨fun y => H y.2 (g y.1),fun y => phase N (-g y.1),F ∘ f,
    (phase_analytic h.nilp _).comp (hg.comp analyticAt_fst).neg,hF.comp_of_eq hf rfl,?_⟩
  filter_upwards [hf.continuousAt.eventually hF',continuousAt_fst.eventually hg',continuousAt_snd.eventually hh]
    with y hF hg hh
  obtain ⟨ha,hb⟩ := hh.agree hg.2.1 (hg.2.2.trans (exp_turn_logCoord hg.1).symm)
  exact ⟨(hh.horizontal _ hg.2.1).1,hF.1,hF.2,ha.symm,fun _ e => (hb _ e).symm⟩

theorem branch (h : Pencils w a Q H N) :
    ∀ᶠ v in 𝓝 (0:(ℂ × E) × ℂ), (v.1 + v.2 • ((1,0):ℂ × E)).1 ≠ 0 →
      HasBranch w a Q (fun t => disk H (v.1 + t • ((1,0):ℂ × E)))
        (fun t => twist N (v.1 + t • ((1,0):ℂ × E))) v.2 := by
  have hv : ∀ᶠ v in 𝓝 (0:(ℂ × E) × ℂ), ‖v.1.1 + v.2‖ < 1 :=
    (continuousAt_fst.fst.add continuousAt_snd).norm.eventually_lt continuousAt_const (by simp)
  have hy : Tendsto (fun v : (ℂ × E) × ℂ => v.1.2) (𝓝 0) (𝓝 0) := continuousAt_fst.snd
  filter_upwards [hv,hy.eventually h.shift] with v hv hh hx
  have he (t : ℂ) : v.1 + t • ((1,0):ℂ × E) = (v.1.1+t,v.1.2) := by ext <;> simp
  rw [he] at hx
  simp only [he,disk,twist]
  let f := fun t : ℂ => v.1.1 + t
  have hf : AnalyticAt ℂ f v.2 := analyticAt_const.add analyticAt_id
  obtain ⟨g,hg,hg'⟩ := branch_parameter hx hv
  let L := g ∘ f
  have hL : AnalyticAt ℂ L v.2 := hg.comp_of_eq hf rfl
  refine ⟨H v.1.2 ∘ L,fun t => phase N (-L t),(phase_analytic h.nilp _).comp hL.neg,?_⟩
  filter_upwards [hf.continuousAt.eventually hg',hL.eventually_analyticAt] with t hg hl
  obtain ⟨ha,hb⟩ := hh.agree hg.2.1 (hg.2.2.trans (exp_turn_logCoord hg.1).symm)
  exact ⟨horizontal_comp (hh.horizontal _ hg.2.1) hl,ha.symm,fun _ e => (hb _ e).symm⟩

end
end ZilberPink.Coordinates.WeightEstimate.Pencils
