import ZilberPink.TwistVariation
import ZilberPink.PeriodRank
import Mathlib.Analysis.Matrix.Normed

/-!
# Tensor operations cannot increase the period rank

A first-order change preserving the original filtration preserves
the induced filtration on every twisted tensor format. The rank
comparison therefore applies to plots on singular subvarieties too.
-/

namespace ZilberPink.Coordinates

open Filter Matrix
open scoped Topology Matrix.Norms.Elementwise

namespace Twist

variable {r d : ℕ} {a : Fin r → ℤ} {B : Vec d → Mat r} (m k : ℕ) (w : ℤ)

private theorem analytic_rep (T : Mat r) (i j : Fin (size r m k w)) :
    AnalyticAt ℂ (fun A : Mat r => rep m k w A i j) T := by
  have hp (p q : Option (Fin r)) : AnalyticAt ℂ (fun A : Mat r => Tensor.pad A p q) T := by
    cases p <;> cases q
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const
    · have hh : AnalyticAt ℂ (id : Mat r → Mat r) T := analyticAt_id
      exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hh _) _
  change AnalyticAt ℂ (fun A => Tensor.rho m k A _ _) T
  unfold Tensor.rho Plucker.power
  apply Finset.analyticAt_fun_prod
  intro l _
  unfold Stack.block
  split
  · exact Finset.analyticAt_fun_prod _ fun _ _ => hp _ _
  exact analyticAt_const

private theorem tangent_left (T : Mat r) (ha : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0) (v : Vec d) :
    tangent (fun t => T * B t) v = T * tangent B v := by
  have he := tangent_mul_frame (A := fun _ => T) (fun _ _ => analyticAt_const) ha v
  have hz : tangent (fun _ : Vec d => T) v = 0 := by ext; simp [tangent]
  simpa only [hz,zero_mul,add_zero] using he

theorem flagKernel_le (ha : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0) (hB : (B 0).det ≠ 0) :
    flagKernel a B ⊆ flagKernel (tag m k w a) (fun t => rep m k w (B t)) := by
  intro v hv
  let C := fun t => (B 0)⁻¹ * B t
  let D : Vec d → Mat r := fun t i j => if a i < a j then 0 else C t i j
  have hC : AnalyticAt ℂ C 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j =>
    analytic_mul_frame (A := fun _ => (B 0)⁻¹) (fun _ _ => analyticAt_const) ha i j
  have hD : AnalyticAt ℂ D 0 := by
    refine analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_
    split
    · exact analyticAt_const
    exact analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hC i) j
  have h₀ : D 0 = C 0 := by
    ext i j
    unfold D
    split
    · rename_i hij
      have hn : i ≠ j := fun he => lt_irrefl _ (he ▸ hij)
      simp [C,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB),hn]
    rfl
  have hd : fderiv ℂ D 0 v = fderiv ℂ C 0 v := by
    ext i j
    have he (S : Vec d → Mat r) (hS : AnalyticAt ℂ S 0) :
        fderiv ℂ S 0 v i j = tangent S v i j := by
      rw [tangent,fderiv_apply (differentiableAt_pi.mp hS.differentiableAt i) j,fderiv_apply hS.differentiableAt i]
      rfl
    rw [he _ hD,he _ hC]
    by_cases hij : a i < a j
    · have ht := (mem_step_iff a _ (isUnit_iff_ne_zero.mpr hB) _ _).mp (hv j) i (by omega)
      change ((B 0)⁻¹ * tangent B v) i j = 0 at ht
      rw [show tangent C v = _ from tangent_left _ ha v,ht]
      simp [tangent,D,hij]
    simp only [tangent,D,if_neg hij]
  let R := fun t => rep m k w (B t)
  have hR (i j) : AnalyticAt ℂ (fun t => R t i j) 0 := Tensor.rho_analyticAt m k ha _ _
  intro j
  refine (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr (rep_det m k w hB)) _ _).mpr fun i hi => ?_
  change ((R 0)⁻¹ * tangent R v) i j = 0
  have he : (fun t => (R 0)⁻¹ * R t) = (fun t => rep m k w (C t)) := by
    funext t
    rw [show C t = _ * _ from rfl,rep_mul,rep_inv m k w hB]
  rw [← tangent_left _ hR,he]
  let f := fun T : Mat r => rep m k w T i j
  have hh : f ∘ D = fun _ => 0 := by
    funext t
    exact rep_zero_of_tag_lt m k w (fun _ _ h => if_pos h) (lt_of_not_ge hi)
  have he' (S : Vec d → Mat r) (hs : AnalyticAt ℂ S 0) :
      fderiv ℂ (f ∘ S) 0 v = fderiv ℂ f (S 0) (fderiv ℂ S 0 v) := by
    have ht : DifferentiableAt ℂ f (S 0) := (analytic_rep m k w (S 0) i j).differentiableAt
    rw [fderiv_comp 0 ht hs.differentiableAt]
    rfl
  change fderiv ℂ (f ∘ C) 0 v = 0
  rw [he' _ hC,← h₀,← hd,← he' _ hD,hh]
  simp

end Twist

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

theorem period_tensorVariation_le (m k : ℕ) (Y : Subvariety X) :
    (V.tensorVariation m k).data.p Y ≤ V.data.p Y := by
  classical
  let W := V.tensorVariation m k
  have h (d : ℕ) (ht : W.periodTest (Y : Set X) d) : (d:ℤ) ≤ V.data.p Y := by
    obtain ⟨i,f,C,hf,hi,hc,hk⟩ := ht
    have hi' : ∀ᶠ t in 𝓝 0, f t ∈ V.patch i := hi.mono fun _ h => h.1
    obtain ⟨B,hb⟩ := V.transversality i d f hf hi'
    have hr : HorizontalFrame W.label (W.H i ∘ f) (fun t => Twist.rep m k V.weight (B t)) :=
      Twist.horizontalFrame m k V.weight hb (hi'.mono fun _ h => (V.polarized i _ h).basis)
    change flagKernel W.label C ⊆ {0} at hk
    rw [hc.flagKernel_eq hr] at hk
    have hk' : flagKernel V.label B ⊆ {0} :=
      (Twist.flagKernel_le m k V.weight hb.analytic hb.flags.self_of_nhds.1).trans hk
    have ht := V.flagRank_le_period hf (hi.mono fun _ hy => hy.2) hi'.self_of_nhds hb
    rwa [flagRank_eq_dim hb.flags.self_of_nhds.1 hk'] at ht
  exact h _ (Nat.findGreatest_spec (Nat.zero_le _) (W.periodTest_zero Y.isIrreducible.1))

end Variation
end ZilberPink.Coordinates
