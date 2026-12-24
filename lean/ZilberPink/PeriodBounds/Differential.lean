import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Matrix.Normed
import ZilberPink.Base
import ZilberPink.ConstantRank
import ZilberPink.EAInverse
import ZilberPink.FlatFlag
import ZilberPink.GradingLieNormalizer
import ZilberPink.PeriodSource
import ZilberPink.PlotEquations
import ZilberPink.SPModelObj

/-!
# Differential image along a fiber at a point of locally maximal rank

The constant rank theorem gives containment in the tangent image
at the center. Linear independence persists near the center, so
the two tangent images have the same dimension.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Filter Module
open scoped Topology
noncomputable section

variable {d : ℕ} {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- At a point of locally maximal differential rank, the image of the
differential is constant near that point on its fiber. -/
theorem range_on_fiber [FiniteDimensional ℂ W] {F : Vec d → W} (hF : AnalyticAt ℂ F 0)
    (hr : ∀ᶠ t in 𝓝 0,
      finrank ℂ (fderiv ℂ F t).toLinearMap.range ≤ finrank ℂ (fderiv ℂ F 0).toLinearMap.range) :
    ∀ᶠ t in 𝓝 0, F t = F 0 → (fderiv ℂ F t).toLinearMap.range = (fderiv ℂ F 0).toLinearMap.range := by
  letI := FiniteDimensional.complete ℂ W
  let A t := (fderiv ℂ F t).toLinearMap
  let b := finBasis ℂ (A 0).range
  choose v hv using fun i => (b i).property
  have hi : LinearIndependent ℂ (fun i => A 0 (v i)) := by
    simp_rw [hv]
    exact b.linearIndependent.map' (A 0).range.subtype (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have hc : ContinuousAt (fun t i => A t (v i)) 0 :=
    continuousAt_pi.mpr fun i => hF.fderiv.continuousAt.clm_apply continuousAt_const
  filter_upwards [ConstantRank.range_le_on_fiber hF hr,
    hc.tendsto.eventually (isOpen_setOf_linearIndependent.mem_nhds hi)] with t ht hi' he
  refine Submodule.eq_of_le_of_finrank_le (ht he) ?_
  have hh : LinearIndependent ℂ (fun i => (A t).rangeRestrict (v i)) :=
    LinearIndependent.of_comp (A t).range.subtype hi'
  simpa only [Fintype.card_fin] using hh.fintype_card_le_finrank

/-- Immersion in the central fiber bounds the differential rank even
without a maximal-rank hypothesis. -/
theorem dim_add_rank_le {e : ℕ} {F : Vec d → W} (hF : AnalyticAt ℂ F 0)
    {g : Vec e → Vec d} (hg : AnalyticAt ℂ g 0) (h0 : g 0 = 0)
    (hi : Function.Injective (fderiv ℂ g 0))
    (hf : ∀ᶠ t in 𝓝 0, F (g t) = F 0) :
    e + finrank ℂ (fderiv ℂ F 0).toLinearMap.range ≤ d := by
  let A := fderiv ℂ F 0
  let B := fderiv ℂ g 0
  have hc : HasFDerivAt (F ∘ g) (A.comp B) 0 := by
    have hd : HasFDerivAt F A (g 0) := by rw [h0]; exact hF.differentiableAt.hasFDerivAt
    exact hd.comp 0 hg.differentiableAt.hasFDerivAt
  have he : A.comp B = 0 := hc.unique ((hasFDerivAt_const (F 0) 0).congr_of_eventuallyEq hf)
  have hle : B.toLinearMap.range ≤ A.toLinearMap.ker := by
    rintro _ ⟨w, rfl⟩
    exact congrArg (fun T : Vec e →L[ℂ] W => T w) he
  have hl := Submodule.finrank_mono hle
  have hr := A.toLinearMap.finrank_range_add_finrank_ker
  have hb : finrank ℂ B.toLinearMap.range = e := by
    rw [LinearMap.finrank_range_of_inj hi]
    simp
  have hd : finrank ℂ (Vec d) = d := by simp
  change e + finrank ℂ A.toLinearMap.range ≤ d
  omega

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Bounding differential rank along a Zariski-dense fiber

At maximal rank the differential image is constant on the fiber
near the chosen point. A closed containment condition propagates
this bound to the entire base.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter Module
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {d e r : ℕ}

private theorem at_maximum {F : Vec d → Mat r} {b : Vec e → Vec d} {s : Vec e}
    (ha : AnalyticAt ℂ F (b s)) (hb : AnalyticAt ℂ b s) (hi : Function.Injective (fderiv ℂ b s))
    (hf : ∀ᶠ u in 𝓝 s, F (b u) = F (b s))
    (hr : ∀ᶠ t in 𝓝 (b s),
      finrank ℂ (fderiv ℂ F t).toLinearMap.range ≤ finrank ℂ (fderiv ℂ F (b s)).toLinearMap.range) :
    (∀ᶠ u in 𝓝 s, (fderiv ℂ F (b u)).toLinearMap.range = (fderiv ℂ F (b s)).toLinearMap.range) ∧
      e + finrank ℂ (fderiv ℂ F (b s)).toLinearMap.range ≤ d := by
  let G := fun t => F (b s + t)
  let g := fun u => b (s + u) - b s
  have h₁ : AnalyticAt ℂ (fun t => b s + t) 0 := analyticAt_const.add analyticAt_id
  have h₂ : AnalyticAt ℂ (fun u => s + u) 0 := analyticAt_const.add analyticAt_id
  have hG : AnalyticAt ℂ G 0 := ha.comp_of_eq h₁ (add_zero _)
  have hg : AnalyticAt ℂ g 0 := (hb.comp_of_eq h₂ (add_zero _)).sub analyticAt_const
  have he (t : Vec d) : fderiv ℂ G t = fderiv ℂ F (b s + t) := fderiv_comp_add_left _
  have hr' : ∀ᶠ t in 𝓝 0,
      finrank ℂ (fderiv ℂ G t).toLinearMap.range ≤ finrank ℂ (fderiv ℂ G 0).toLinearMap.range := by
    have h : Tendsto (fun t => b s + t) (𝓝 0) (𝓝 (b s)) := by simpa using h₁.continuousAt.tendsto
    filter_upwards [h.eventually hr] with t ht
    rw [he t, he 0, add_zero]
    exact ht
  constructor
  · have h : Tendsto (fun u => b u - b s) (𝓝 s) (𝓝 0) := by
      simpa using hb.continuousAt.tendsto.sub (tendsto_const_nhds (x:=b s))
    filter_upwards [hf, h.eventually (range_on_fiber hG hr')] with u hu hh
    simpa only [G, fderiv_comp_add_left, add_zero, add_sub_cancel] using hh (by simpa [G] using hu)
  · have h : Tendsto (fun u => s + u) (𝓝 0) (𝓝 s) := by simpa using h₂.continuousAt.tendsto
    have hi' : Function.Injective (fderiv ℂ g 0) := by
      simpa only [g, fderiv_sub_const, fderiv_comp_add_left, add_zero] using hi
    have hf' : ∀ᶠ u in 𝓝 0, G (g u) = G 0 := by simpa [G, g] using h.eventually hf
    rw [← show fderiv ℂ G 0 = fderiv ℂ F (b s) by rw [he, add_zero]]
    exact dim_add_rank_le hG hg (by simp [g]) hi' hf'

/-- A Zariski-dense immersed germ in the identity fiber forces one of
the translated differential images to contain all the others. -/
theorem dense_fiber {B : ModelObj} {x : B.X} (Q : B.M.LocalPlot univ x d)
    {F : Vec d → Mat r} (hF : AnalyticAt ℂ F 0)
    (R : B.X → Submodule ℂ (Mat r))
    (hdrop : ∀ k : ℕ, IsClosed {y | finrank ℂ (R y) ≤ k})
    (hcont : ∀ L, IsClosed {y | R y ≤ L})
    (hrange : ∀ᶠ t in 𝓝 0, (fderiv ℂ F t).toLinearMap.range =
      (R (Q.g t)).map (LinearMap.mulLeft ℂ (F t)))
    {b : Vec e → Vec d} (hb : AnalyticAt ℂ b 0) (hb0 : b 0 = 0)
    (hi : Function.Injective (fderiv ℂ b 0)) (hf : ∀ᶠ u in 𝓝 0, F (b u) = 1)
    (hden : ∀ S : Set B.X, IsClosed S → (∀ᶠ s in 𝓝 0, Q.g (b s) ∈ S) → S = univ) :
    ∃ z : B.X, (∀ y, R y ≤ R z) ∧ e + finrank ℂ (R z) ≤ d := by
  classical
  let p := Q.g ∘ b
  have ht : Tendsto b (𝓝 0) (𝓝 0) := hb0 ▸ hb.continuousAt.tendsto
  have hp : B.M.Plot p := by
    obtain ⟨j, hj, ha⟩ := Q.plot
    exact ⟨j, ht.eventually hj, ha.comp_of_eq hb hb0⟩
  have hinj : ∀ᶠ s in 𝓝 0, Function.Injective (fderiv ℂ b s) :=
    hb.fderiv.continuousAt (ContinuousLinearMap.isOpen_injective.mem_nhds hi)
  obtain ⟨δ, hδ, hU⟩ := Metric.mem_nhds_iff.mp
    (hp.eventually_plot.and (hb.eventually_analyticAt.and (hinj.and (hf.eventually_nhds.and
      (ht.eventually (hF.eventually_analyticAt.and hrange.eventually_nhds))))))
  let U := Metric.ball (0 : Vec e) δ
  let a := fun y => finrank ℂ (R y)
  let P := fun k => ∃ s ∈ U, a (p s) = k
  have hle (y) : a y ≤ finrank ℂ (Mat r) := (R y).finrank_le
  obtain ⟨s, hs, he⟩ := Nat.findGreatest_spec (hle (p 0))
    (show P (a (p 0)) from ⟨0, Metric.mem_ball_self hδ, rfl⟩)
  have hmax (y : B.X) : a y ≤ a (p s) := by
    have heq : {w | a w ≤ a (p s)} = univ := by
      apply hden _ (hdrop _)
      filter_upwards [Metric.ball_mem_nhds 0 hδ] with u hu
      change a (p u) ≤ a (p s)
      rw [he]
      exact Nat.le_findGreatest (hle (p u)) (show P (a (p u)) from ⟨u, hu, rfl⟩)
    exact (show y ∈ {w | a w ≤ a (p s)} from heq.symm ▸ mem_univ y)
  obtain ⟨_, hbs, his, hfs, has, hrs⟩ := hU hs
  have hj : ∀ᶠ u in 𝓝 s, (fderiv ℂ F (b u)).toLinearMap.range = R (p u) := by
    filter_upwards [hfs, hbs.continuousAt.tendsto.eventually hrs] with u hu h
    rw [h, hu, LinearMap.mulLeft_one, Submodule.map_id]
    rfl
  have hs' := hj.self_of_nhds
  have hr : ∀ᶠ t in 𝓝 (b s),
      finrank ℂ (fderiv ℂ F t).toLinearMap.range ≤ finrank ℂ (fderiv ℂ F (b s)).toLinearMap.range := by
    filter_upwards [hrs] with t h
    rw [h, hs']
    exact (Submodule.finrank_map_le _ _).trans (hmax (Q.g t))
  obtain ⟨hh, hd⟩ := at_maximum has hbs his (hfs.mono fun _ h => h.trans hfs.self_of_nhds.symm) hr
  rw [hs'] at hd
  refine ⟨p s, ?_, hd⟩
  let S := {y | R y ≤ R (p s)}
  have hS : IsClosed S := hcont _
  have hl : ∀ᶠ u in 𝓝 s, p u ∈ S := by
    filter_upwards [hj, hh] with u hu hv
    exact (hu.symm.trans (hv.trans hs')).le
  have hm : MapsTo p U S := B.M.continue_closed (convex_ball _ _).isPreconnected
    (fun _ h => (hU h).1) hS hs hl
  have heq := hden S hS (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hδ) hm)
  intro y
  exact (show y ∈ S from heq.symm ▸ mem_univ y)

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## A germ with left logarithmic derivative in a fixed subspace

Surjectivity onto the subspace at the identity forces bracket closure.
For a bracket-closed subspace, conjugation by the germ preserves it
and acts trivially on its Lie normalizer modulo the subspace.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Filter Matrix
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {d r : ℕ} {F : Vec d → Mat r} {L : Submodule ℂ (Mat r)}

private abbrev Op (r : ℕ) := Mat r →L[ℂ] Mat r

private def μ : Mat r →L[ℂ] Op r := LinearMap.toContinuousLinearMap
  (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℂ (Mat r)))

private theorem tangent_mem {t : Vec d} {D : Vec d →L[ℂ] Mat r} (hf : HasFDerivAt F D t)
    (hg : ∀ᶠ s in 𝓝 t, F s ∈ L) (v : Vec d) : D v ∈ L := by
  obtain ⟨N, hN⟩ := L.exists_isCompl
  let Q := (N.projection L hN.symm).toContinuousLinearMap
  have hQ (X) : Q X = 0 ↔ X ∈ L := Submodule.projection_apply_eq_zero_iff hN.symm
  have he : Q ∘ F =ᶠ[𝓝 t] fun _ => 0 := hg.mono fun _ h => (hQ _).mpr h
  have h := (Q.hasFDerivAt.comp t hf).unique
    ((hasFDerivAt_const _ t).congr_of_eventuallyEq he)
  exact (hQ _).mp (DFunLike.congr_fun h v)

/-- Antisymmetrizing the derivative of the left logarithmic derivative
cancels the Hessian and gives the bracket of the two tangent vectors. -/
theorem closed_of_log_derivative (hf : AnalyticAt ℂ F 0) (he : F 0 = 1)
    (h : ∀ᶠ t in 𝓝 0, ∀ v, (F t)⁻¹ * fderiv ℂ F t v ∈ L)
    (hr : (fderiv ℂ F 0).toLinearMap.range = L) : GradingLie.Closed L := by
  let D := fderiv ℂ F
  have ha (u v : Vec d) : fderiv ℂ D 0 u v - D 0 u * D 0 v ∈ L := by
    let g := fun A : Mat r => A⁻¹
    have hg : AnalyticAt ℂ g (F 0) := analytic_inv_frame_at (by simp [he])
    let ev := ContinuousLinearMap.apply ℂ (Mat r) v
    have hi := hg.differentiableAt.hasFDerivAt.comp 0 hf.differentiableAt.hasFDerivAt
    have hj := ev.hasFDerivAt.comp 0 hf.fderiv.differentiableAt.hasFDerivAt
    have hk := μ.hasFDerivAt_of_bilinear hi hj
    have hx := tangent_mem hk (h.mono fun _ ht => ht v) u
    change (F 0)⁻¹ * fderiv ℂ D 0 u v + fderiv ℂ g (F 0) (D 0 u) * D 0 v ∈ L at hx
    simpa [he, g, fderiv_inverse_one, sub_eq_add_neg] using hx
  intro A hA B hB
  obtain ⟨u, rfl⟩ := hr.ge hA
  obtain ⟨v, rfl⟩ := hr.ge hB
  have hs : fderiv ℂ D 0 v u = fderiv ℂ D 0 u v :=
    hf.contDiffAt.isSymmSndFDerivAt le_top v u
  have ht := L.sub_mem (ha v u) (ha u v)
  rw [hs] at ht
  change D 0 u * D 0 v - D 0 v * D 0 u ∈ L
  convert ht using 1; abel

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
local notation "OpE" => E →L[ℂ] E

/-- Write C(t)L in a fixed complementary chart. If every derivative
of C(t) on L lies in C(t)L, the projection along C(t)L is constant. -/
private theorem displacement_mem {L : Submodule ℂ E} {C : Vec d → OpE} {S : Set E}
    (hS : ∀ A ∈ L, A ∈ S) (h₀ : C 0 = 1)
    (h : ∀ᶠ t in 𝓝 0, DifferentiableAt ℂ C t ∧
      ∀ v A, A ∈ S → ∃ X ∈ L, fderiv ℂ C t v A = C t X) :
    ∀ᶠ t in 𝓝 0, ∀ A ∈ S, C t A - A ∈ L := by
  obtain ⟨N, hN⟩ := L.exists_isCompl
  let P : OpE := (L.projection N hN).toContinuousLinearMap
  let Q : OpE := 1 - P
  have hm (X) : P X ∈ L := Submodule.projection_apply_mem hN X
  have hf (X) (hx : X ∈ L) : P X = X := Submodule.projection_apply_left hN ⟨X, hx⟩
  have hQ (X) : Q X = 0 ↔ X ∈ L := by
    change X - P X = 0 ↔ _
    rw [sub_eq_zero]
    exact ⟨fun h => h.symm ▸ hm X, fun h => (hf X h).symm⟩
  -- U(t) agrees with C(t) on L and with the identity on N.
  let R : OpE →L[ℂ] OpE := (ContinuousLinearMap.compL ℂ E E E).flip P
  let U : Vec d → OpE := fun t => R (C t) + Q
  have hU : U 0 = 1 := by
    change C 0 * P + (1 - P) = 1
    rw [h₀, one_mul, add_sub_cancel]
  have hL (t) (X) (hx : X ∈ L) : U t X = C t X := by
    change C t (P X) + Q X = C t X
    rw [hf X hx, (hQ X).mpr hx, add_zero]
  have du (t) (ht : DifferentiableAt ℂ C t) : HasFDerivAt U (R.comp (fderiv ℂ C t)) t :=
    (R.hasFDerivAt.comp t ht.hasFDerivAt).add_const Q
  have hu : ∀ᶠ t in 𝓝 0, IsUnit (U t) := (du 0 h.self_of_nhds.1).continuousAt.eventually
    (Units.isOpen.mem_nhds (show IsUnit (U 0) by simp [hU]))
  obtain ⟨a, ha, hb⟩ := Metric.mem_nhds_iff.mp (h.and hu)
  let B := Metric.ball (0 : Vec d) a
  -- K = Q U⁻¹ projects onto N along C(t)L. Its derivative vanishes
  -- because U⁻¹ U' takes values in L.
  let M : OpE →L[ℂ] OpE := ContinuousLinearMap.compL ℂ E E E Q
  let K : Vec d → OpE := fun t => M (Ring.inverse (U t))
  have dk (t) (ht : t ∈ B) : HasFDerivAt K (0 : Vec d →L[ℂ] OpE) t := by
    obtain ⟨⟨hc, hd⟩, hi⟩ := hb ht
    let V := (↑(hi.unit⁻¹) : OpE)
    let D := -ContinuousLinearMap.mulLeftRight ℂ OpE V V
    have hv : HasFDerivAt Ring.inverse D (U t) := hasFDerivAt_ringInverse hi.unit
    have hk := M.hasFDerivAt.comp t (hv.comp t (du t hc))
    have hz : M.comp (D.comp (R.comp (fderiv ℂ C t))) = 0 := by
      ext v A : 2
      change Q (-(V (fderiv ℂ C t v (P (V A))))) = 0
      obtain ⟨X, hx, he⟩ := hd v _ (hS _ (hm (V A)))
      have he' : V (U t X) = X := DFunLike.congr_fun (Units.inv_mul hi.unit) X
      rw [he, ← hL t X hx, he', map_neg, (hQ _).mpr hx, neg_zero]
    exact hz ▸ hk
  have hk (t) (ht : t ∈ B) : K t = Q := by
    have he := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
      (fun t ht => (dk t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (dk t ht).fderiv) ht (Metric.mem_ball_self ha)
    rw [he]
    change Q * Ring.inverse (U 0) = Q
    simp [hU]
  have hs (t) (ht : t ∈ B) (X) (hx : X ∈ L) : Q (C t X) = 0 := by
    rw [← hL t X hx, ← hk t ht]
    change (Q * Ring.inverse (U t) * U t) X = 0
    rw [mul_assoc, Ring.inverse_mul_cancel _ (hb ht).2, mul_one, (hQ X).mpr hx]
  filter_upwards [Metric.ball_mem_nhds 0 ha] with t ht A hA
  let ev := Q.comp (ContinuousLinearMap.apply ℂ E A)
  have dz (s) (ht : s ∈ B) : HasFDerivAt (ev ∘ C) (0 : Vec d →L[ℂ] E) s := by
    have he : ev.comp (fderiv ℂ C s) = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      change Q (fderiv ℂ C s v A) = 0
      obtain ⟨X, hx, he⟩ := (hb ht).1.2 v A hA
      rw [he, hs s ht X hx]
    rw [← he]
    exact ev.hasFDerivAt.comp s (hb ht).1.1.hasFDerivAt
  have he := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun t ht => (dz t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (dz t ht).fderiv) ht (Metric.mem_ball_self ha)
  change Q (C t A) = Q (C 0 A) at he
  rw [← hQ, map_sub, he, h₀, ContinuousLinearMap.one_apply, sub_self]

end

/-- Inner transport by the germ acts trivially modulo L on the Lie
normalizer of L. A single neighborhood works for the entire normalizer. -/
theorem conjugate_sub_mem (hf : AnalyticAt ℂ F 0) (he : F 0 = 1)
    (h : ∀ᶠ t in 𝓝 0, ∀ v, (F t)⁻¹ * fderiv ℂ F t v ∈ L)
    (hc : GradingLie.Closed L) :
    ∀ᶠ t in 𝓝 0, ∀ A : Mat r, (∀ X ∈ L, A * X - X * A ∈ L) →
      F t * A * (F t)⁻¹ - A ∈ L := by
  let C : Vec d → Op r := fun t => (μ.flip (F t)⁻¹).comp (μ (F t))
  let S := {A : Mat r | ∀ X ∈ L, A * X - X * A ∈ L}
  have h₀ : C 0 = 1 := by
    apply ContinuousLinearMap.ext
    intro A
    change F 0 * A * (F 0)⁻¹ = A
    simp [he]
  refine displacement_mem (C := C) (S := S) hc h₀ ?_
  have hn : ∀ᶠ t in 𝓝 0, (F t).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.comp hf.continuousAt).eventually_ne (by simp [he])
  filter_upwards [h, hf.eventually_analyticAt, eventually_eventually_nhds.mpr hn] with t ht ha hu
  have hi := isUnit_iff_ne_zero.mpr hu.self_of_nhds
  have hg := (analytic_inv_frame_at hu.self_of_nhds).comp ha
  have hd : DifferentiableAt ℂ C t :=
    (μ.flip.differentiableAt.comp t hg.differentiableAt).clm_comp
      (μ.differentiableAt.comp t ha.differentiableAt)
  refine ⟨hd, fun v A hA => ?_⟩
  let X := (F t)⁻¹ * fderiv ℂ F t v
  have hX : X * A - A * X ∈ L := by
    simpa only [neg_sub] using L.neg_mem (hA X (ht v))
  refine ⟨X * A - A * X, hX, ?_⟩
  -- Differentiate C(t)A · F(t) = F(t) · A.
  let ev := ContinuousLinearMap.apply ℂ (Mat r) A
  have hl := μ.hasFDerivAt_of_bilinear (ev.hasFDerivAt.comp t hd.hasFDerivAt)
    ha.differentiableAt.hasFDerivAt
  have hr := (μ.flip A).hasFDerivAt.comp t ha.differentiableAt.hasFDerivAt
  have he' : (fun t => C t A * F t) =ᶠ[𝓝 t] fun t => F t * A := by
    filter_upwards [hu] with s hs
    change F s * A * (F s)⁻¹ * F s = _
    rw [mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs), mul_one]
  have hh := DFunLike.congr_fun (hl.unique (hr.congr_of_eventuallyEq he')) v
  change F t * A * (F t)⁻¹ * fderiv ℂ F t v + fderiv ℂ C t v A * F t =
    fderiv ℂ F t v * A at hh
  have hD : fderiv ℂ F t v = F t * X := by
    unfold X
    rw [←mul_assoc, mul_nonsing_inv _ hi, one_mul]
  rw [mul_assoc (F t * A)] at hh
  change F t * A * X + fderiv ℂ C t v A * F t = fderiv ℂ F t v * A at hh
  rw [hD] at hh
  apply ((isUnit_iff_isUnit_det _).mpr hi).mul_right_cancel
  change fderiv ℂ C t v A * F t = F t * (X * A - A * X) * (F t)⁻¹ * F t
  rw [mul_assoc, nonsing_inv_mul _ hi, mul_one, mul_sub, ←mul_assoc (F t) X A, ←mul_assoc (F t) A X]
  exact eq_sub_of_add_eq' hh

end
end ZilberPink.Coordinates.HorizontalDimension
