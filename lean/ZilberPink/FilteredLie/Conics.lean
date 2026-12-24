import ZilberPink.FilteredLie.Intertwiners
import ZilberPink.Recenter.Comparisons

/-!
# Ternary summands along algebraic curves
-/

/-!
## Transporting a projective correspondence on two conic germs
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open FrameConjugate Fuchsian.SpinSquare Rotation Filter Matrix
open scoped Topology
noncomputable section

/-- Conjugation of the Taylor coefficients in the given coordinates. -/
def LineJets (σ : ℂ ≃+* ℂ) (u v : ℂ → Vec 3) : Prop :=
  ∀ i n, Related σ n (fun t => u t i) (fun t => v t i)

variable {σ : ℂ ≃+* ℂ} {u v U V : ℂ → Vec 3}

namespace LineJets

theorem dot (h : LineJets σ u U) (x : Vec 3) (n : ℕ) :
    Related σ n (fun t => x ⬝ᵥ u t) (fun t => (σ ∘ x) ⬝ᵥ U t) := by
  have hj (i : Fin 3) := (Related.const (x i)).mul (h i n)
  simp only [dotProduct, Fin.sum_univ_three, Function.comp_apply]
  exact ((hj 0).add (hj 1)).add (hj 2)

theorem action (h : LineJets σ u U) (A : Mat 3) :
    LineJets σ (fun t => A.mulVec (u t)) (fun t => (A.map σ).mulVec (U t)) :=
  fun i n => h.dot (A i) n

theorem comp (h : LineJets σ u U) {f g : ℂ → ℂ}
    (hr : ∀ n, Related σ n f g) (hz : f 0 = 0) (hz' : g 0 = 0) :
    LineJets σ (u ∘ f) (U ∘ g) := fun i n => related_comp (h i n) (hr n) hz hz'

theorem spans (h : LineJets σ u U) (hu : SpanningGerm u) : SpanningGerm U := by
  intro w hw
  let z := σ.symm ∘ w
  have he : σ ∘ z = w := funext fun i => σ.apply_symm_apply (w i)
  have hz : z = 0 := hu z ((related_zero (h.dot z)).mpr (by rwa [he]))
  rw [←he, hz]
  ext; simp

theorem minors (h : LineJets σ u U) (hv : LineJets σ v V)
    (he : ∀ᶠ t in 𝓝 0, ∃ c : ℂ, u t = c • v t) :
    ∀ᶠ t in 𝓝 0, ∀ i j, U t i * V t j = U t j * V t i := by
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  have hr n := ((h i n).mul (hv j n)).sub ((h j n).mul (hv i n))
  have hh := (related_zero hr).mp (he.mono fun _ ⟨a, ha⟩ => by
    simp only [ha, Pi.smul_apply, smul_eq_mul, mul_right_comm, sub_self])
  exact hh.mono fun _ ht => sub_eq_zero.mp ht

variable {a : Fin 3 → ℤ} {B : Mat 3}

private def slope (σ : ℂ ≃+* ℂ) (J : Indices a) (B : Mat 3) (u : ℂ → Vec 3) (t : ℂ) :=
  ((B⁻¹.map σ).mulVec (u t)) J.j / ((B⁻¹.map σ).mulVec (u t)) J.i

theorem parameter_jets (h : LineJets σ u U) (J : Indices a) (hi : component B J.i (u 0) ≠ 0) :
    ∃ f : ℂ → ℂ, ∀ n, Related σ n (parameter J B u) f := by
  have he := h.action B⁻¹
  refine ⟨slope σ J B U, fun n => ?_⟩
  have hh := (he J.j n).mul (inverse (he J.i) hi n)
  change Related _ _ (fun t => B⁻¹.mulVec (u t) J.j / B⁻¹.mulVec (u t) J.i)
    (fun t => ((B⁻¹.map σ).mulVec (U t)) J.j / ((B⁻¹.map σ).mulVec (U t)) J.i)
  simpa only [div_eq_mul_inv] using hh

end LineJets

open private pull_minors from ZilberPink.Recenter.Ramification

variable {a : Fin 3 → ℤ} {Q : Matrix (Fin 3) (Fin 3) ℚ} {B A : Mat 3}

theorem conjugate_moving_lines (J : Indices a) (hB : Polarized 0 a Q B)
    (hu : MovingConic a Q B u) (hv : MovingConic a Q B v)
    (hU : LineJets σ u U) (hV : LineJets σ v (fun t => A.mulVec (V t))) (hA : A.det ≠ 0) :
    ∃ (n : ℕ) (s s' : ℂ → ℂ), 0 < n ∧ (∀ k, Related σ k s s') ∧ s 0 = 0 ∧ s' 0 = 0 ∧
      (∀ᶠ t in 𝓝 0, ∃ c : ℂ, u (t^n) = c • v (s t)) ∧
      Carries A⁻¹ (fun t => U (t^n)) (V ∘ s') := by
  obtain ⟨_, h₀, hf⟩ := hu.parametrized J hB
  obtain ⟨_, h₁, hg⟩ := hv.parametrized J hB
  obtain ⟨f, hf'⟩ := hU.parameter_jets J (J.top hB.basis hu.nonzero hu.high).1
  obtain ⟨g, hg'⟩ := hV.parameter_jets J (J.top hB.basis hv.nonzero hv.high).1
  rw [h₀] at hf
  rw [h₁] at hg
  obtain ⟨n, s, s', hn, hr, hz, hz', he, _⟩ := conjugate_branch hf' hg' h₀ h₁ hf hg
  let w := fun t : ℂ => t^n
  have hw : w 0 = 0 := zero_pow hn.ne'
  have hw' (k) : Related σ k w w := Related.id.pow _
  have hi {b} (h : MovingConic a Q B b) : ∀ᶠ t in 𝓝 0, component B J.i (b t) ≠ 0 :=
    ((component B J.i).continuous.continuousAt.comp h.analytic.continuousAt).eventually_ne
      (J.top hB.basis h.nonzero h.high).1
  have hm : ∀ᶠ t in 𝓝 0, ∃ c : ℂ, u (w t) = c • v (s t) := by
    filter_upwards [he, (hw ▸ (hw' 0).first.continuousAt.tendsto).eventually (hu.null.and (hi hu)),
      (hz ▸ (hr 0).first.continuousAt.tendsto).eventually (hv.null.and (hi hv))] with t he' h h'
    apply same_ray J hB h.1 h'.1 h.2 h'.2
    exact (mul_comm _ _).trans ((div_eq_div_iff h'.2 h.2).mp he'.symm)
  have hh := (hU.comp hw' hw hw).minors (hV.comp hr hz hz') hm
  exact ⟨n, s, s', hn, hr, hz, hz', hm, hh.mono fun _ h => pull_minors hA h⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Period rays in local ternary summands

The marking and the rational projection are local. The monodromy
group may permute the summands.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffineLine PlaneVariation Fuchsian.SpinSquare Matrix Filter
open scoped Topology
noncomputable section

structure BlockRay (r : ℕ) where
  P : Finset ℂ
  x : Space P
  center : coord x = 0
  V : Variation (model P) r
  weight : V.weight = 0
  proj : MTQuotient r 3
  frame : Dimension.Frame
  H : ℂ → Mat 3
  initial : H 0 = frame.H
  u : ℂ → Vec 3
  conic : MovingConic frame.label frame.Q frame.H u
  marked : ∀ᶠ t in 𝓝 0,
    line P t ∈ V.patch x ∧ Polarized 0 frame.label frame.Q (H t) ∧
    WeightZeroMap proj.q V.label (V.H x (line P t)) frame.label (H t) ∧
    WeightZeroMap proj.sectionMap frame.label (H t) V.label (V.H x (line P t)) ∧
    u t ∈ piece frame.label (H t) 1
  scalar : ∀ M : Mat 3,
    (∀ X ∈ lieSpace (V.rational_algebraicMonodromy x), Commute M (proj.l X)) →
      ∃ c : ℂ, M = c • (1 : Mat 3)

namespace BlockRay
variable {r : ℕ} (X : BlockRay r)

def top (t : ℂ) := step X.frame.label (X.H t) 1

theorem spans : SpanningGerm X.u := by
  obtain ⟨J⟩ := Rotation.exists_indices X.frame.polarized X.frame.shape
  exact X.conic.spans J X.frame.polarized

theorem top_iff : ∀ᶠ t in 𝓝 0, ∀ v, v ∈ X.top t ↔ ∃ c : ℂ, v = c • X.u t := by
  filter_upwards [X.marked,X.conic.analytic.continuousAt.eventually_ne X.conic.nonzero] with t ht hn v
  refine ⟨Permuted.highest_multiple ht.2.1 X.frame.shape hn ht.2.2.2.2,?_⟩
  rintro ⟨c,rfl⟩
  exact piece_le_step le_rfl (FiniteMonodromy.columns_smul ht.2.2.2.2 c)

structure Comparison (X Y : BlockRay r) (σ : ℂ ≃+* ℂ) (S : Mat 3) : Prop where
  det : S.det ≠ 0
  jets : LineJets σ X.u (fun t => S.mulVec (Y.u t))

end BlockRay
end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Nearby tests for the scalar commutant in a ternary quotient
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter.BlockRay
open AffineLine PlaneVariation Matrix Filter Set
open scoped Topology
noncomputable section
variable {r : ℕ} (X : BlockRay r)

/-- The disk is chosen before the matrix. In particular the matrix
can come from a model of a graph smooth only away from the center. -/
theorem near_scalar : ∀ᶠ t in 𝓝 0, ∀ M : Mat 3,
    (∃ᶠ s in 𝓝[≠] t, MapsTo M.mulVec (X.top s) (X.top s)) → ∃ c : ℂ, M = c • (1 : Mat 3) := by
  obtain ⟨R,hR,hh⟩ := Metric.mem_nhds_iff.mp (X.conic.analytic.eventually_analyticAt.and X.top_iff)
  let D := Metric.ball (0:ℂ) R
  have hD : ∀ᶠ t in 𝓝 0, t ∈ D := Metric.ball_mem_nhds _ hR
  filter_upwards [hD] with t ht M hM
  apply projective_rigidity X.conic.analytic X.conic.analytic X.spans
    (fun h => X.conic.nonzero h.self_of_nhds) (by simp)
  · let f := fun i j s => M.mulVec (X.u s) i * X.u s j
    have ha (i j) : AnalyticOnNhd ℂ (f i j) D := by
      intro s hs
      have hu := analyticAt_pi_iff.mp (hh hs).1
      have hl (k) : AnalyticAt ℂ (fun t => M i k * X.u t k) s := analyticAt_const.mul (hu k)
      simp only [f,mulVec,dotProduct,Fin.sum_univ_three]
      exact (((hl 0).add (hl 1)).add (hl 2)).mul (hu j)
    have hf (i j) : EqOn (f i j) (f j i) D := by
      refine (ha i j).eqOn_of_preconnected_of_eventuallyEq (ha j i) (convex_ball _ _).isPreconnected ht
        (((ha i j t ht).frequently_eq_iff_eventually_eq (ha j i t ht)).mp ?_)
      have hT := (Metric.isOpen_ball.eventually_mem ht).filter_mono (nhdsWithin_le_nhds (s := {t}ᶜ))
      refine (hM.and_eventually hT).mono fun s ⟨hm,hs⟩ => ?_
      have hu := (hh hs).2
      obtain ⟨c,hc⟩ := (hu _).mp (hm ((hu (X.u s)).mpr ⟨1,(one_smul _ _).symm⟩))
      simp only [f,hc,Pi.smul_apply,smul_eq_mul,mul_right_comm]
    exact hD.mono fun _ hs i j => hf i j hs
  exact .of_forall fun _ i j => by simp [mul_comm]

theorem monodromy_near : ∀ᶠ t in 𝓝 0, ∀ (h : line X.P t ∈ X.V.patch X.x),
    MapsTo (X.V.transition (X.V.covers _) h).act (lieSpace (X.V.rational_algebraicMonodromy X.x))
      (lieSpace (X.V.rational_algebraicMonodromy (line X.P t))) := by
  have hh := X.V.open_connectedPatch (smooth X.P) X.x X.x (X.V.mem_connectedPatch X.x)
  have hk : ∀ᶠ t in 𝓝 0, line X.P t ∈ X.V.connectedPatch X.x := by
    rw [←X.center]
    exact (line_curve X.P).near (coord_notMem X.x) ((line_coord X.x).symm ▸ hh)
  filter_upwards [hk] with t ht h
  obtain ⟨γ,he⟩ := X.V.exists_transition_path (X.V.mem_connectedPatch _) ht
  rw [←he]
  exact (X.V.transportChange γ).maps_lie (X.V.transport_maps_algebraicMonodromy γ)

end
end ZilberPink.Coordinates.FlagJets.Recenter.BlockRay

/-!
## The polarization determined by a moving conic

A symmetric form vanishing on a moving ternary period germ is
proportional to its polarization. The null equation passes through
Taylor comparison because the polarization has rational coefficients.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Fuchsian.SpinSquare Rotation Matrix Filter FrameConjugate
open private sum_indices from ZilberPink.SpinRotateConic
open private cancel_germ from ZilberPink.Recenter.Conic
open private pull pull_mul pull_smul pull_injective from ZilberPink.Similitude
open scoped Topology
noncomputable section

local notation "ι" => algebraMap ℚ ℂ
variable {a : Fin 3 → ℤ} {Q : Matrix (Fin 3) (Fin 3) ℚ} {B U : Mat 3} {u : ℂ → Vec 3}

private theorem quartic {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hz : f 0 = 0)
    (hn : ¬ ∀ᶠ t in 𝓝 0, f t = 0) {a b c d e : ℂ}
    (h : ∀ᶠ t in 𝓝 0, a + f t * (b + f t * (c + f t * (d + f t * e))) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have aux {z : ℂ} {g : ℂ → ℂ} (h : ∀ᶠ t in 𝓝 0, z + f t * g t = 0) (hg : AnalyticAt ℂ g 0) :
      z = 0 ∧ ∀ᶠ t in 𝓝 0, g t = 0 := by
    have h₀ : z = 0 := by simpa [hz] using h.self_of_nhds
    refine ⟨h₀,cancel_germ hf hg hn ?_⟩
    rw [h₀] at h
    exact h.mono fun t ht hne => (mul_eq_zero.mp (by simpa only [zero_add] using ht)).resolve_left hne
  obtain ⟨ha,hb⟩ := aux h (by fun_prop)
  obtain ⟨hb,hc⟩ := aux hb (by fun_prop)
  obtain ⟨hc,hd⟩ := aux hc (by fun_prop)
  obtain ⟨hd,he⟩ := aux hd analyticAt_const
  exact ⟨ha,hb,hc,hd,he.self_of_nhds⟩

private theorem pull_value (A M : Mat 3) (v : Vec 3) :
    A.mulVec v ⬝ᵥ M.mulVec (A.mulVec v) = v ⬝ᵥ (pull A M).mulVec v := by
  rw [dotProduct_mulVec,vecMul_mulVec,←dotProduct_mulVec,mulVec_mulVec]
  rfl

private theorem pull_symmetric {M : Mat 3} (h : M.transpose = M) (A : Mat 3) :
    (pull A M).transpose = pull A M := by
  simp only [pull,transpose_mul,transpose_transpose,h,mul_assoc]

private theorem form_zero (h : MovingConic a Q B u) (J : Indices a) (hb : Polarized 0 a Q B)
    (hs : U.transpose = U) (hn : ∀ᶠ t in 𝓝 0, u t ⬝ᵥ U.mulVec (u t) = 0)
    (hz : pull B U J.i J.k = 0) : U = 0 := by
  let G := pull B U
  let f := parameter J B u
  have hs' (l m) : G m l = G l m := congrFun (congrFun (pull_symmetric hs B) l) m
  change G J.i J.k = 0 at hz
  obtain ⟨hc,h₀,hm⟩ := h.parametrized J hb
  obtain ⟨c,hc',he⟩ := J.conic_ne hb
  have ht := ((component B J.i).continuous.continuousAt.comp h.analytic.continuousAt).eventually_ne
    (J.top hb.basis h.nonzero h.high).1
  have hh : ∀ᶠ t in 𝓝 0, G J.i J.i + f t * (2 * G J.i J.j + f t * (G J.j J.j +
      f t * (2 * c * G J.j J.k + f t * (c ^ 2 * G J.k J.k)))) = 0 := by
    filter_upwards [hn,h.null,ht] with t hu hv hi
    let w := B⁻¹.mulVec (u t)
    change w J.i ≠ 0 at hi
    have hj : w J.j = f t * w J.i := (div_mul_cancel₀ _ hi).symm
    have hk : w J.k = c * (f t) ^ 2 * w J.i := by
      have he' : w J.i * w J.k = c * w J.j ^ 2 := he _ hv
      rw [hj] at he'
      apply mul_left_cancel₀ hi
      linear_combination he'
    have hw : B.mulVec w = u t := by rw [show w = B⁻¹.mulVec (u t) from rfl,mulVec_mulVec,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hb.basis),one_mulVec]
    rw [←hw,pull_value] at hu
    change w ⬝ᵥ G.mulVec w = 0 at hu
    simp only [mulVec,dotProduct,sum_indices J,hs' J.i J.j,hs' J.i J.k,hs' J.j J.k,hz,hj,hk] at hu
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero 2 hi)
    linear_combination hu
  rw [h₀] at hm
  obtain ⟨hii,hij,hjj,hjk,hkk⟩ := quartic hc h₀ hm hh
  have h₁ := (mul_eq_zero.mp hij).resolve_left (by norm_num)
  have h₂ := (mul_eq_zero.mp hjk).resolve_left (mul_ne_zero (by norm_num) hc')
  have h₃ := (mul_eq_zero.mp hkk).resolve_left (pow_ne_zero _ hc')
  have hG : G = 0 := by
    ext l m
    rcases J.cases l with rfl|rfl|rfl <;> rcases J.cases m with rfl|rfl|rfl <;>
      simp only [hs' J.i J.j,hs' J.i J.k,hs' J.j J.k,hii,h₁,hz,hjj,h₂,h₃,Matrix.zero_apply]
  apply pull_injective hb.basis
  simpa only [G,pull,mul_zero,zero_mul] using hG

private theorem form_symmetric (hb : Polarized 0 a Q B) : (Q.map ι).transpose = Q.map ι :=
  congrArg (fun A : Matrix (Fin 3) (Fin 3) ℚ => A.map ι) hb.symmetric_three

private theorem form_nonzero (hb : Polarized 0 a Q B) : Q.map ι ≠ 0 := by
  intro he
  apply hb.nondegenerate
  have hz : Q = 0 := Matrix.ext fun i j => Rat.cast_eq_zero.mp (congrArg (fun M : Mat 3 => M i j) he)
  rw [hz,det_zero (show Nonempty (Fin 3) from ⟨0⟩)]

/-- The null period germ determines its symmetric form up to scale. -/
theorem MovingConic.unique_form (h : MovingConic a Q B u) (J : Indices a) (hb : Polarized 0 a Q B)
    (hs : U.transpose = U) (hn : ∀ᶠ t in 𝓝 0, u t ⬝ᵥ U.mulVec (u t) = 0) :
    ∃ c : ℂ, U = c • Q.map ι := by
  have hQ : ∀ᶠ t in 𝓝 0, u t ⬝ᵥ (Q.map ι).mulVec (u t) = 0 := by simpa only [pairing_eq_dotProduct] using h.null
  have hne : pull B (Q.map ι) J.i J.k ≠ 0 := fun hz =>
    form_nonzero hb (form_zero h J hb (form_symmetric hb) hQ hz)
  let c := pull B U J.i J.k / pull B (Q.map ι) J.i J.k
  refine ⟨c,sub_eq_zero.mp (form_zero h J hb ?_ ?_ ?_)⟩
  · rw [transpose_sub,transpose_smul,hs,form_symmetric hb]
  · filter_upwards [hn,hQ] with t ht hu
    rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,ht,hu,smul_zero,sub_self]
  have he : pull B (U - c • Q.map ι) = pull B U - c • pull B (Q.map ι) := by
    simp only [pull,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc]
  rw [he,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sub_eq_zero]
  exact (div_mul_cancel₀ _ hne).symm

private theorem form_fixed (σ : ℂ ≃+* ℂ) (Q : Matrix (Fin 3) (Fin 3) ℚ) :
    (Q.map ι).map σ = Q.map ι :=
  Matrix.ext fun i j => map_ratCast σ (Q i j)

variable {r : ℕ} {X Y : BlockRay r} {σ : ℂ ≃+* ℂ} {S : Mat 3}

theorem BlockRay.Comparison.similar (h : X.Comparison Y σ S) :
    ∃ c : ℂ, c ≠ 0 ∧ S.transpose * X.frame.Q.map ι * S = c • Y.frame.Q.map ι := by
  let v := fun t => S.mulVec (Y.u t)
  let M := X.frame.Q.map ι
  have hM : M.map σ = M := form_fixed σ X.frame.Q
  have hj := h.jets.action M
  rw [hM] at hj
  have hr (n) : Related σ n (fun t => X.u t ⬝ᵥ M.mulVec (X.u t)) (fun t => v t ⬝ᵥ M.mulVec (v t)) := by
    have ht (i) := (h.jets i n).mul (hj i n)
    simp only [dotProduct,Fin.sum_univ_three]
    exact ((ht 0).add (ht 1)).add (ht 2)
  have hn : ∀ᶠ t in 𝓝 0, Y.u t ⬝ᵥ (pull S M).mulVec (Y.u t) = 0 := by
    have hz := (related_zero hr).mp (show ∀ᶠ t in 𝓝 0, X.u t ⬝ᵥ M.mulVec (X.u t) = 0 by
      simpa only [M,pairing_eq_dotProduct] using X.conic.null)
    simpa only [v,pull_value] using hz
  obtain ⟨J⟩ := exists_indices Y.frame.polarized Y.frame.shape
  obtain ⟨c,hc⟩ := Y.conic.unique_form J Y.frame.polarized (pull_symmetric (form_symmetric X.frame.polarized) S) hn
  refine ⟨c,fun he => form_nonzero X.frame.polarized (pull_injective h.det ?_),hc⟩
  rw [hc,he,zero_smul]
  simp [pull]

/-- Comparing S with any of its field conjugates preserves the source
polarization up to a nonzero scalar. -/
theorem BlockRay.Comparison.similitude (h : X.Comparison Y σ S) (τ : ℂ ≃+* ℂ) :
    S * S⁻¹.map τ ∈ similitudeGroup X.frame.Q := by
  obtain ⟨c,hc,he⟩ := h.similar
  let M := X.frame.Q.map ι
  let N := Y.frame.Q.map ι
  have hτ : pull (S.map τ) M = τ c • N := by
    have hh := congrArg (fun G : Mat 3 => G.map τ) he
    dsimp only at hh
    have hs : (c • Y.frame.Q.map ι).map τ = τ c • N := by
      ext i j
      change τ (c * (Y.frame.Q i j : ℂ)) = τ c * (Y.frame.Q i j : ℂ)
      rw [map_mul,map_ratCast]
    rw [Matrix.map_mul,Matrix.map_mul,form_fixed,hs] at hh
    exact hh
  have hn := (map_ne_zero τ).mpr hc
  have hh : pull S M = (c / τ c) • pull (S.map τ) M := by
    rw [hτ,smul_smul,div_mul_cancel₀ _ hn]
    exact he
  have hu : S.map τ * S⁻¹.map τ = 1 := by
    change τ.mapMatrix S * τ.mapMatrix S⁻¹ = 1
    rw [←map_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det),map_one]
  refine ⟨?_,_,div_ne_zero hc hn,?_⟩
  · rw [det_mul]
    exact mul_ne_zero h.det (MatrixWords.det_map_aut τ (S.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr h.det)).ne_zero)
  change pull (S * S⁻¹.map τ) M = _ • M
  rw [pull_mul,hh,pull_smul,←pull_mul,hu]
  simp [pull]

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Rigidity along a polynomially dependent pair of local ternary periods

The quotient maps respect the Hodge structures in local markings.
On a smooth model of the pair, the comparison lifts to a map between
the chosen steps of the full systems. Projection of any such map is
unique up to a scalar because the first projection is dominant.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter.BlockRay

open Matrix AffineLine PlaneVariation Set Filter Function Descent
open private step_near from ZilberPink.FilteredLie.Intertwiners
open scoped Topology
noncomputable section

variable {r : ℕ} (X Y : BlockRay r)

private structure AtPoint (i : Space X.P) : Prop where
  patch : i ∈ X.V.patch X.x
  proj : MapsTo X.proj.q.mulVec (step X.V.label (X.V.H X.x i) 1) (X.top (coord i))
  lift : MapsTo X.proj.sectionMap.mulVec (X.top (coord i)) (step X.V.label (X.V.H X.x i) 1)
  scalar : ∀ M : Mat 3, (∀ᶠ s in 𝓝 (coord i), MapsTo M.mulVec (X.top s) (X.top s)) →
    ∃ c : ℂ, M = c • (1 : Mat 3)
  mono : MapsTo (X.V.transition (X.V.covers i) patch).act
    (lieSpace (X.V.rational_algebraicMonodromy X.x)) (lieSpace (X.V.rational_algebraicMonodromy i))

private theorem off_origin : (0 : ℂ) ∉ X.P := X.center ▸ coord_notMem X.x

private theorem at_near : ∀ᶠ t in 𝓝 0, AtPoint X (line X.P t) := by
  filter_upwards [X.marked, X.near_scalar, X.monodromy_near,
    X.P.finite_toSet.isClosed.isOpen_compl.eventually_mem X.off_origin] with t ht hs hg hd
  have hb := (X.V.polarized _ _ ht.1).basis
  refine ⟨ht.1, ?_, ?_, ?_, hg ht.1⟩
  · rw [coord_line hd]
    exact ht.2.2.1.maps_step hb ht.2.1.basis 1
  · rw [coord_line hd]
    exact ht.2.2.2.1.maps_step ht.2.1.basis hb 1
  rw [coord_line hd]
  exact fun M h => hs M (h.filter_mono nhdsWithin_le_nhds).frequently

private def projAt {i : Space X.P} (hi : AtPoint X i) : MTQuotient r 3 :=
  X.proj.comp (MTQuotient.ofChange (X.V.transition hi.patch (X.V.covers i)))

variable {A : ModelObj} {z : A.X} {f : A.X → Space X.P}

private theorem maps_near (hf : A.M.RegularInCharts (model X.P) f)
    (h : A.M.Near z (fun u => AtPoint X (f u))) :
    A.M.Near z (fun u =>
      MapsTo (X.projAt h.self).q.mulVec (step X.V.label (X.V.H (f z) (f u)) 1) (X.top (coord (f u))) ∧
      MapsTo (X.projAt h.self).sectionMap.mulVec (X.top (coord (f u))) (step X.V.label (X.V.H (f z) (f u)) 1)) := by
  let e := X.V.transition h.self.patch (X.V.covers (f z))
  have ht := hf.preimage_near (step_near (A := ClosedFamily.plane X.P) X.V 1 h.self.patch)
  apply (h.and ht).mono
  rintro u ⟨hu, hv⟩
  constructor
  · intro v hw
    change (X.proj.q * e.l).mulVec v ∈ _
    rw [← mulVec_mulVec]
    exact hu.proj (hv.le (mem_image_of_mem _ hw))
  intro v hw
  change (e.v * X.proj.sectionMap).mulVec v ∈ _
  rw [← mulVec_mulVec]
  exact (e.reverse_image hv).le (mem_image_of_mem _ (hu.lift hw))

private theorem scalar_pullback (hf : A.M.RegularInCharts (model X.P) f) (hd : DenseRange f)
    (h : AtPoint X (f z)) (M : Mat 3)
    (hc : ∀ T ∈ lie ((X.V.pullback hf).algebraicMonodromy z),
      M * (X.projAt h).l T = (X.projAt h).l T * M) :
    ∃ c : ℂ, M = c • (1 : Mat 3) := by
  let e := X.V.transition (X.V.covers (f z)) h.patch
  apply X.scalar M
  intro T hT
  have hh : e.act T ∈ lieSpace ((X.V.pullback hf).rational_algebraicMonodromy z) := by
    rw [X.V.pullback_monodromy_lie_of_dense (A := A) (B := ClosedFamily.plane X.P) hf hd]
    exact h.mono hT
  have he : (X.projAt h).l (e.act T) = X.proj.l T := by
    change X.proj.q * e.v * (e.l * T * e.v) * (e.l * X.proj.sectionMap) = X.proj.q * T * X.proj.sectionMap
    rw [Matrix.mul_assoc e.l, Matrix.mul_assoc X.proj.q, ← Matrix.mul_assoc e.v, e.vl, Matrix.one_mul,
      ← Matrix.mul_assoc X.proj.q, Matrix.mul_assoc _ e.v, ← Matrix.mul_assoc e.v, e.vl, Matrix.one_mul]
  change M * X.proj.l T = X.proj.l T * M
  rw [← he]
  exact hc _ hh

/-- The comparison matches the period lines throughout the germ.
Neither projection has to be invariant under the full monodromy group. -/
theorem projectively_rational_of_graph {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    (hna : ¬ ∀ᶠ t in 𝓝 0, a t = a 0) (hax : a 0 = 0) (hby : b 0 = 0)
    {q : MvPolynomial (Fin 2) ℂ} (hq : q ≠ 0) (hrel : ∀ᶠ t in 𝓝 0, MvPolynomial.eval ![a t, b t] q = 0)
    {E : Mat 3} (he : E.det ≠ 0) (hf : ∀ᶠ t in 𝓝 0, E.mulVec '' X.top (a t) = Y.top (b t)) :
    ∃ (R : RationalChange 3) (c : ℂ), E = c • R.l := by
  have h₁ : Tendsto a (𝓝 0) (𝓝 0) := by simpa only [hax] using ha.continuousAt.tendsto
  have h₂ : Tendsto b (𝓝 0) (𝓝 0) := by simpa only [hby] using hb.continuousAt.tendsto
  obtain ⟨A, f, g, z, hu, hv, hd, hh⟩ := PlaneBranch.model_near_arc
    (H := fun s t => AtPoint X (line X.P s) ∧ AtPoint Y (line Y.P t) ∧ E.mulVec '' X.top s = Y.top t)
    ha hb hna (hax.symm ▸ X.off_origin) (hby.symm ▸ Y.off_origin) hq hrel
    ((h₁.eventually X.at_near).and ((h₂.eventually Y.at_near).and hf))
  simp only [line_coord] at hh
  have hX := hh.mono fun _ ht => ht.1
  have hY := hh.mono fun _ ht => ht.2.1
  let P := X.projAt hX.self
  let Q := Y.projAt hY.self
  have h := ((hh.mono fun _ ht => ht.2.2).and (X.maps_near hu hX)).and (Y.maps_near hv hY)
  refine projectively_rational_block (A := A) (z := z) (q := 1) (X.V.pullback hu) (Y.V.pullback hv)
    (X.weight.trans Y.weight.symm) P Q he (X.scalar_pullback hu hd hX.self) ?_ ?_
  · apply h.mono
    rintro t ⟨⟨ht, hp⟩, hq'⟩ v hw
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact hq'.2 (ht.le (mem_image_of_mem _ (hp.1 hw)))
  intro L hL
  let M := Q.q * L * P.sectionMap
  have hz : A.M.Near z (fun t =>
      MapsTo (E⁻¹ * M).mulVec (X.top (coord (f t))) (X.top (coord (f t)))) := by
    apply (h.and hL).mono
    rintro t ⟨⟨⟨ht, hp⟩, hq'⟩, hl⟩ v hw
    have hm : M.mulVec v ∈ E.mulVec '' X.top (coord (f t)) := by
      rw [ht, show M = Q.q * L * P.sectionMap from rfl, ← mulVec_mulVec, ← mulVec_mulVec]
      exact hq'.1 (hl (hp.2 hw))
    obtain ⟨w, hw', he'⟩ := hm
    rw [← mulVec_mulVec, ← he', mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr he), one_mulVec]
    exact hw'
  obtain ⟨c, hc⟩ := hX.self.scalar (E⁻¹ * M) (PlaneBranch.eventually_of_dominant hu hd hz)
  refine ⟨c, ?_⟩
  change M = c • E
  simpa only [← mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr he), one_mul, mul_smul_comm, mul_one]
    using congrArg (E * ·) hc

end
end ZilberPink.Coordinates.FlagJets.Recenter.BlockRay
