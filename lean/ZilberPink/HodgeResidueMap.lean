import ZilberPink.HodgeResidueGauge
import ZilberPink.HodgeResidueIntertwiner

/-! Flat maps on a punctured disk are constant in compatible logarithmic coordinates. -/

namespace ZilberPink.Coordinates.Variation.LogPuncture

open Filter Matrix HodgeMinors Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d e : ℕ} {M : ProjectiveModel X n}
    {V : Variation M d} {W : Variation M e} {p : ℂ} {r : ℝ} {f : ℂ → X}
    {x y : X} {T : RationalChange d} {S : RationalChange e}
    (G : V.LogPuncture p r f x T) (H : W.LogPuncture p r f y S)

def marking (z : ℂ) := G.A (logParameter G.k 1 z)

theorem marking_shift {z : ℂ} (hz : ‖Complex.exp z‖ ≤ 1) : G.marking (z+turn) = T⁻¹ * G.marking z := by
  unfold marking
  rw [show logParameter G.k 1 (z+turn) = _ from logParameter_translate ..,Nat.cast_one,one_mul,
    G.shift _ (logParameter_mem G.bounds.ramified.pos 1 hz)]

theorem marking_near {z : ℂ} (hz : ‖Complex.exp z‖ ≤ 1) :
    let g := f ∘ powerDisk p r 1 ∘ Complex.exp
    ∀ᶠ t in 𝓝 z, (G.marking t).l = (G.marking z).l * V.patchMatrix (g z) (g t) := by
  have hh := (G.flat _ (logParameter_mem G.bounds.ramified.pos 1 hz)).2
  filter_upwards [(analytic_logParameter G.k 1 z).continuousAt.eventually hh] with t ht
  obtain ⟨_,ht⟩ := ht
  simp only [Function.comp_apply,← param_logParameter p r G.bounds.ramified.pos.ne',marking,ht,RationalChange.mul_l]
  rfl

variable (A : ℂ → Matrix (Fin e) (Fin d) ℂ)

def flatMap (z : ℂ) := (H.marking z).l * A (Complex.exp z) * (G.marking z).v

private theorem const_halfplane {B : ℂ → Matrix (Fin e) (Fin d) ℂ}
    (hb : ∀ z, ‖Complex.exp z‖ < 1 → B =ᶠ[𝓝 z] (fun _ => B z)) {z w : ℂ}
    (hz : ‖Complex.exp z‖ < 1) (hw : ‖Complex.exp w‖ < 1) : B z = B w := by
  let U : Set ℂ := {z | z.re < 0}
  have h (t : ℂ) : t ∈ U ↔ ‖Complex.exp t‖ < 1 := by simp [U,Complex.norm_exp]
  have ho : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hc : IsPreconnected U := ((convex_Iio (0:ℝ)).linear_preimage Complex.reCLM.toLinearMap).isPreconnected
  have hd (t : ℂ) (ht : t ∈ U) : HasDerivAt B 0 t :=
    (hasDerivAt_const t (B t)).congr_of_eventuallyEq (hb t ((h t).mp ht))
  exact ho.is_const_of_deriv_eq_zero hc (fun _ ht => (hd _ ht).differentiableAt.differentiableWithinAt)
    (fun _ ht => (hd _ ht).deriv) ((h z).mpr hz) ((h w).mpr hw)

theorem exists_constant_map (ha : ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 →
    let g := f ∘ powerDisk p r 1
    ∀ᶠ u in 𝓝 t, W.patchMatrix (g t) (g u) * A u = A t * V.patchMatrix (g t) (g u)) :
    ∃ B : Matrix (Fin e) (Fin d) ℂ, S.l * B = B * T.l ∧ H.D.L * B = B * G.D.L ∧
      ∀ t : ℂ, t ≠ 0 → ‖t‖ < 1 → H.toLog t * A t * G.diskBasis t = B := by
  let b := flatMap G H A
  have he (z : ℂ) : (H.marking z).l * A (Complex.exp z) = b z * (G.marking z).l := by
    unfold b flatMap
    rw [Matrix.mul_assoc,(G.marking z).vl,Matrix.mul_one]
  have hl (z : ℂ) (hz : ‖Complex.exp z‖ < 1) : b =ᶠ[𝓝 z] (fun _ => b z) := by
    filter_upwards [G.marking_near hz.le,H.marking_near hz.le,
      Complex.continuous_exp.continuousAt.eventually (ha _ (Complex.exp_ne_zero _) hz)] with u hv hw hu
    have h : (H.marking u).l * A (Complex.exp u) = b z * (G.marking u).l := by
      simp only [Function.comp_apply] at hv hw hu
      rw [hv,hw,Matrix.mul_assoc,hu,← Matrix.mul_assoc,he,Matrix.mul_assoc]
    change (H.marking u).l * A (Complex.exp u) * (G.marking u).v = b z
    rw [h,Matrix.mul_assoc,(G.marking u).lv,Matrix.mul_one]
  let z : ℂ := -1
  let B := b z
  have hz : ‖Complex.exp z‖ < 1 := by simp [z,Complex.norm_exp]
  have hv : Complex.exp (z+turn) = Complex.exp z := by
    rw [Complex.exp_add,show Complex.exp turn = 1 from Complex.exp_two_pi_mul_I,mul_one]
  have hi : S.l * B = B * T.l := by
    have h := const_halfplane hl (hv.symm ▸ hz) hz
    change (H.marking (z+turn)).l * A (Complex.exp (z+turn)) * (G.marking (z+turn)).v = B at h
    rw [hv,H.marking_shift hz.le,G.marking_shift hz.le] at h
    change (S.v * (H.marking z).l) * A (Complex.exp z) * ((G.marking z).v * T.l) = B at h
    calc
      _ = S.l * ((S.v * (H.marking z).l) * A (Complex.exp z) * ((G.marking z).v * T.l)) := by rw [h]
      _ = _ := by simp only [← Matrix.mul_assoc,S.lv,Matrix.one_mul];rfl
  refine ⟨B,hi,H.D.intertwine G.D hi,fun t ht hr => ?_⟩
  have hh : ‖Complex.exp (Complex.log t)‖ < 1 := by rw [Complex.exp_log ht];exact hr
  have hm := he (Complex.log t)
  rw [Complex.exp_log ht,const_halfplane hl hh hz] at hm
  have hu : H.toLog t * A t = B * G.toLog t := by
    change phase H.D.L (logCoord t) * (H.marking _).l * A t =
      B * (phase G.D.L (logCoord t) * (G.marking _).l)
    rw [Matrix.mul_assoc,hm,← Matrix.mul_assoc,H.D.intertwine_phase G.D hi,Matrix.mul_assoc]
  rw [hu,diskBasis,Matrix.mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (G.toLog_det _)),Matrix.mul_one]

end
end ZilberPink.Coordinates.Variation.LogPuncture
