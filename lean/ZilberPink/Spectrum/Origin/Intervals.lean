import ZilberPink.Spectrum.Origin.Action
import ZilberPink.Spectrum.Origin.Directions
import ZilberPink.Spectrum.Reference.Products

/-!
# Decomposing an exponentially small perturbation of the identity

The operator norms of the two invertible matrices and their inverses
are bounded independently of the dimension. See §H3b of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open scoped Matrix.Norms.L2Operator
variable {V : Type} [Fintype V] [DecidableEq V] {g : Matrix V V ℂ}

theorem half_bounds (h : ‖g-1‖ ≤ 1/2) : g.det ≠ 0 ∧ ‖g‖ ≤ 2 ∧ ‖g⁻¹‖ ≤ 2 := by
  have h₁ : ‖(1 : Matrix V V ℂ)‖ ≤ 1 := by
    simpa using (Matrix.permMatrix_l2_opNorm_le (𝕜 := ℂ) (1 : Equiv.Perm V))
  have hu : IsUnit g := by
    have he : ‖1-g‖ < 1 := by rw [norm_sub_rev]; linarith
    simpa using (isUnit_one_sub_of_norm_lt_one he)
  have hd := g.isUnit_iff_isUnit_det.mp hu
  refine ⟨hd.ne_zero, by linarith [norm_sub_norm_le g 1], ?_⟩
  have he := norm_mul_le (g-1) g⁻¹
  rw [sub_mul, Matrix.mul_nonsing_inv g hd, one_mul, norm_sub_rev] at he
  linarith [norm_sub_norm_le g⁻¹ 1, mul_le_mul_of_nonneg_right h (norm_nonneg g⁻¹)]

theorem decay_split {x : ℝ} (hx : 0 ≤ x) (hg : ‖g-1‖ ≤ Real.exp (-x) / 2) :
    ∃ D : Matrix V V ℂ, D.det ≠ 0 ∧ ‖D‖ ≤ 2 ∧ ‖D⁻¹‖ ≤ 2 ∧ ‖g‖ ≤ 2 ∧ ‖g⁻¹‖ ≤ 2 ∧
      g = 1 + (Real.exp (-x) : ℂ) • D - (Real.exp (-x) : ℂ) • 1 := by
  have hh : ‖g-1‖ ≤ 1/2 := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)]
  let a : ℂ := Real.exp (-x)
  have ha : a ≠ 0 := by simp [a]
  let D := 1 + a⁻¹ • (g-1)
  have hD : ‖D-1‖ ≤ 1/2 := by
    dsimp only [D, a]
    rw [add_sub_cancel_left, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), inv_mul_le_iff₀ (Real.exp_pos _)]
    linarith
  obtain ⟨hd,hd₁,hd₂⟩ := half_bounds hD
  obtain ⟨_,hg₁,hg₂⟩ := half_bounds hh
  refine ⟨D,hd,hd₁,hd₂,hg₁,hg₂,?_⟩
  change g = 1 + a • D - a • 1
  dsimp only [D]
  rw [smul_add, smul_smul, mul_inv_cancel₀ ha, one_smul]
  abel

end ZilberPink.Spectrum.Presentation

/-!
## Order bound for a perturbation of the identity

Copy the input into three tags with coefficients $1,1,-1$. The
exponential factor acts on the last two outputs by a shift, so
the map on variables has coefficient bound one. This implements
the use of §B2 in the exponential error argument of §H3 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter Matrix
noncomputable section

theorem System.Literal.combination {γ : Type} [Fintype γ] {X : γ → Type}
    [∀ t, Fintype (X t)] {V : Type} [Fintype V] [DecidableEq V]
    (A : System X V) (g D : Matrix V V ℂ) (hg : g.det ≠ 0) (hD : D.det ≠ 0)
    (a : ℝ) (he : g = 1 + (Real.exp a : ℂ) • D - (Real.exp a : ℂ) • 1) :
    (A.change g hg).Literal ((A.join ((A.change D hD).scale a)).join (A.scale a)) 1 := by
  have hi := uniform_id (X:=X) (μ:=A.μ)
  have hn := uniform_scalar (X:=X) (μ:=A.μ) (-1) (by simp : ‖(-1 : ℂ)‖ ≤ 1)
  refine ⟨_,(hi.fork hi).fork hn,fun u y hy => ?_⟩
  obtain ⟨v,rfl⟩ := (mulVec_surjective_iff_isUnit.mpr ((isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr hg))) y
  have hv := (A.act_change g hg u v).mp hy
  have hd := ((A.change D hD).act_scale u (D.mulVec v) a).mpr ((A.act_change D hD u v).mpr hv)
  have hm := (A.act_scale _ _ a).mpr (System.act_smul hv (-1))
  refine (System.act_join _ _ _ _ _).mpr
    ⟨_,_,(System.act_join _ _ _ _ _).mpr ⟨_,_,hv,hd,rfl⟩,hm,?_⟩
  rw [he,sub_mulVec,add_mulVec,smul_mulVec,smul_mulVec,one_mulVec,neg_one_smul,smul_neg,sub_eq_add_neg]

theorem Scales.change_combination {α : Type*} {l : Filter α} (M : Scales l) (V : α → Type)
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (g D : ∀ i, Matrix (V i) (V i) ℂ) (hg : ∀ i, (g i).det ≠ 0) (hD : ∀ i, (D i).det ≠ 0)
    (w : ℝ) (he : ∀ᶠ i in l, g i = 1 + (Real.exp (w / (M.P i).τ) : ℂ) • D i -
      (Real.exp (w / (M.P i).τ) : ℂ) • 1) (x : (M.calculus V).Space) :
    Family.changeMap g hg x ≤ (x ⊔ (M.action V).iso w (Family.changeMap D hD x)) ⊔
      (M.action V).iso w x := by
  obtain ⟨A,rfl⟩ := (M.calculus V).point_surjective x
  simp only [Family.changeMap_point,Calculus.Action.iso_point,← Calculus.point_sup,Calculus.point_le_point]
  apply (M.calculus V).le_of_inc
  exact he.mono fun i h => System.Literal.combination (A.sys i) (g i) (D i) (hg i) (hD i) _ h

end
end ZilberPink.Spectrum.Presentation

/-!
## Fixed intervals for exponential errors

This is the bounded-interval step of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*, §H3, “Robustness under
exponential errors”. The signal is held fixed in the inner limit.
-/

namespace ZilberPink.Spectrum.Presentation.Scales
open Matrix Filter Origin
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
variable {α : Type*} {L : Ultrafilter α} (M : Scales (L : Filter α))
local notation "l" => (L : Filter α)

private theorem temperature_zero : Tendsto (fun i => (M.P i).τ) l (𝓝 0) := by
  obtain ⟨_,hb⟩ := M.sizes
  exact squeeze_zero' (Eventually.of_forall fun i => (M.P i).positive.le) (hb.mono fun _ hi => hi.1)
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp M.large))

variable (V : α → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    {R : ℝ} (hR : 0 < R) (hs : ∀ i, M.s i = Fintype.card (V i) * R)
    (A : Family M V) (hA : ∀ᶠ i in (L : Filter α), (M.P i).Neutral (A.sys i))
    (g : ∀ i, Matrix (V i) (V i) ℂ) (hg : ∀ i, (g i).det ≠ 0)
local notation "T" => M.shifted V hR hs
local notation "O" => Calculus.point (M.calculus V) A
local notation "F" => Family.changeMap (M:=M) g hg

include hR hs hA in
/-- Bounds in the original operator norms suffice at fixed signal. -/
theorem origin_bounded {C : ℝ} (hc : ∀ᶠ i in l, ‖g i‖ ≤ C ∧ ‖(g i)⁻¹‖ ≤ C) :
    (F) O = O := by
  have ht : Tendsto (fun i => ((M.P i).τ/R * C)^2) l (𝓝 0) := by
    simpa using (((M.temperature_zero.div_const R).mul_const C).pow 2)
  have hz : Tendsto (fun i => (singularLaw (g i) ((M.P i).τ/R)).second) l (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun i => ?_) ?_ ht
    · rw [singularLaw_second]
      positivity
    filter_upwards [hc] with i hi
    have he := (g i).mul_nonsing_inv (isUnit_iff_ne_zero.mpr (hg i))
    have h : C ≤ Real.exp C := by linarith only [Real.add_one_le_exp C]
    obtain ⟨hp,hq⟩ := CauchyGate.abs_log_le ((norm_nonneg _).trans hi.1) he
      (hi.1.trans h) (hi.2.trans h)
    exact singularLaw_bound _ he hp hq
  exact (M.origin_stable V hR hs A hA g hg hz).1

omit [∀ i, Nonempty (V i)] in
/-- Fixing one point forces the determinant correction to vanish. -/
private theorem equal_of_le (ho : (F) O = O) {x : (M.calculus V).Space} (hx : (F) x ≤ x) :
    (F) x = x := by
  have ha := congrArg (M.calculus V).value ho
  change (A.change g hg).value = A.value at ha
  rw [Family.value_change,add_eq_left] at ha
  have he : (M.calculus V).value ((F) x) = (M.calculus V).value x := by
    obtain ⟨B,rfl⟩ := (M.calculus V).point_surjective x
    change (B.change g hg).value = B.value
    rw [Family.value_change,ha,add_zero]
  by_contra hn
  exact ((M.calculus V).value_strictMono (lt_of_le_of_ne hx hn)).ne he

include hA in
/-- At width `b-a` in panel units, an error below this exponential
threshold acts identically on the whole order interval. -/
theorem origin_interval {a b : ℝ} (hab : a ≤ b)
    (he : ∀ᶠ i in l, ‖g i - 1‖ ≤ Real.exp ((a-b)*R/(M.P i).τ)/2)
    {x : (M.calculus V).Space} (ha : (T).sh a O ≤ x) (hb : x ≤ (T).sh b O) :
    (F) x = x := by
  classical
  let w := (a-b)*R
  let p i := Real.exp (w/(M.P i).τ)
  have hw : w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) hR.le
  have hh i : ∃ D : Matrix (V i) (V i) ℂ, D.det ≠ 0 ∧
      (‖g i-1‖ ≤ p i/2 → ‖D‖ ≤ 2 ∧ ‖D⁻¹‖ ≤ 2 ∧ ‖g i‖ ≤ 2 ∧ ‖(g i)⁻¹‖ ≤ 2 ∧
        g i = 1 + (p i : ℂ) • D - (p i : ℂ) • 1) := by
    by_cases hp : ‖g i-1‖ ≤ p i/2
    · have hi := neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hw (M.P i).positive.le)
      obtain ⟨D,hD,h⟩ := decay_split (g:=g i) hi (by rwa [neg_neg])
      rw [neg_neg] at h
      exact ⟨D,hD,fun _ => h⟩
    exact ⟨1,by simp,fun h => (hp h).elim⟩
  choose D hD hd using hh
  have h := he.mono fun i hi => hd i hi
  have ho := M.origin_bounded V hR hs A hA g hg (C:=2) (h.mono fun _ v => ⟨v.2.2.1,v.2.2.2.1⟩)
  have ho' := M.origin_bounded V hR hs A hA D hD (C:=2) (h.mono fun _ v => ⟨v.1,v.2.1⟩)
  have hy := (Family.changeMap D hD).monotone hb
  change Family.changeMap D hD x ≤ Family.changeMap D hD ((M.action V).iso (R*b) O) at hy
  rw [Family.changeMap_shift,ho'] at hy
  have hl (y : (M.calculus V).Space) (hy : y ≤ (M.action V).iso (R*b) O) :
      (M.action V).iso w y ≤ x := by
    refine (((M.action V).iso w).monotone hy).trans ?_
    rw [Calculus.Action.iso_add,show w+R*b = R*a by unfold w; ring]
    exact ha
  apply M.equal_of_le V A g hg ho
  refine (M.change_combination V g D hg hD w (h.mono fun _ v => v.2.2.2.2) x).trans ?_
  exact sup_le (sup_le le_rfl (hl _ hy)) (hl x hb)

end
end ZilberPink.Spectrum.Presentation.Scales

/-!
## Matrices agreeing to exponential precision

At fixed signal, the action on the radial directions at the
origin is the same as that of the ideal unitary. This proves
the robustness step in §H3 of OpenAI, *Adelic comparison for
tensors and Hodge filtrations* in the space of presentations.
-/

namespace ZilberPink.Spectrum.Presentation.Scales
open Matrix Filter Origin
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
variable {α : Type*} {L : Ultrafilter α} (M : Scales (L : Filter α))
local notation "l" => (L : Filter α)


/-- Any strict reduction of the exponent absorbs a fixed prefactor. -/
private theorem decay_eventually {c w : ℝ} (hw : w < c) (C : ℝ) :
    ∀ᶠ i in l, C * Real.exp (-c/(M.P i).τ) ≤ Real.exp (-w/(M.P i).τ)/2 := by
  have ht : Tendsto (fun i => 2*C*(M.P i).τ) l (𝓝 0) := by
    simpa using (temperature_zero M).const_mul (2*C)
  filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hw))] with i hi
  let t := (M.P i).τ
  have he : 2*C ≤ Real.exp ((c-w)/t) := by
    have h₁ := (le_div_iff₀ (M.P i).positive).mpr hi.le
    linarith only [h₁,Real.add_one_le_exp ((c-w)/t)]
  have h := mul_le_mul_of_nonneg_right he (Real.exp_pos (-c/t)).le
  rw [← Real.exp_add,show (c-w)/t + -c/t = -w/t by ring] at h
  exact (le_div_iff₀ (by norm_num)).mpr ((by ring : C*Real.exp (-c/t)*2 =
    2*C*Real.exp (-c/t)).le.trans h)

variable (V : α → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    {R : ℝ} (hR : 0 < R) (hs : ∀ i, M.s i = Fintype.card (V i) * R)
    (A : Family M V) (hA : ∀ᶠ i in (L : Filter α), (M.P i).Neutral (A.sys i))
    (g : ∀ i, Matrix (V i) (V i) ℂ) (hg : ∀ i, (g i).det ≠ 0)
local notation "T" => M.shifted V hR hs
local notation "O" => Calculus.point (M.calculus V) A
local notation "F" => Family.changeMap (M:=M) g hg

variable (U : ∀ i, Matrix (V i) (V i) ℂ) (hU : ∀ i, (U i).det ≠ 0)
local notation "G" => Family.changeMap (M:=M) U hU

/-- The approximation is measured in the unscaled operator norm.
The positive exponent need only be fixed during the inner limit. -/
structure Exponential (c : ℝ) : Prop where
  pos : 0 < c
  ideal : ∀ᶠ i in (L : Filter α), ‖U i‖ ≤ 1 ∧ ‖(U i)⁻¹‖ ≤ 1
  error : ∃ C : ℝ, ∀ᶠ i in (L : Filter α), ‖g i - U i‖ ≤ C*Real.exp (-c/(M.P i).τ)

include hA in
theorem agree_interval {c a b : ℝ} (h : M.Exponential V g U c) (hab : a ≤ b) (hw : (b-a)*R < c)
    {x : (M.calculus V).Space} (ha : (T).sh a O ≤ x) (hb : x ≤ (T).sh b O) :
    (F) x = (G) x := by
  let D i := (U i)⁻¹ * g i
  have hD i : (D i).det ≠ 0 := by simp [D,det_mul,det_nonsing_inv,hg,hU]
  have hd i : U i * D i = g i := by rw [show D i = (U i)⁻¹ * g i from rfl,
    ← mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hU i)),one_mul]
  obtain ⟨C,hC⟩ := h.error
  have he : ∀ᶠ i in l, ‖D i - 1‖ ≤ Real.exp ((a-b)*R/(M.P i).τ)/2 := by
    filter_upwards [h.ideal,hC,M.decay_eventually hw C] with i hu hi hx
    have hh : D i - 1 = (U i)⁻¹ * (g i-U i) := by
      rw [mul_sub,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hU i))]
    rw [hh,show (a-b)*R = -((b-a)*R) by ring]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (hi.trans hx))
  have hM := Family.changeMap_mul U D hU hD (fun i => by rw [hd]; exact hg i) x
  rw [M.origin_interval V hR hs A hA D hD hab he ha hb] at hM
  simpa only [hd] using hM.symm

local notation "J" => M.changeOutputs V hR hs g hg
local notation "K" => M.changeOutputs V hR hs U hU

include hA in
/-- Both actions fix the origin. They agree on tangent directions
even for unbounded operands. -/
theorem robust {c : ℝ} (h : M.Exponential V g U c) :
    (F) O = O ∧ (G) O = O ∧
    ∃ (P : (T).Tails O ((J).map O)) (Q : (T).Tails O ((K).map O)),
      ∀ x, (T).tangentDist O ((J).rebased P x) ((K).rebased Q x) = 0 := by
  let r := c/(4*R)
  have hr : 0 < r := div_pos h.pos (mul_pos (by norm_num) hR)
  have hw : (r - -r)*R < c := by
    rw [show (r - -r)*R = c/2 by unfold r; field_simp; ring]
    linarith only [h.pos]
  have he {x} (ha : (T).sh (-r) O ≤ x) (hb : x ≤ (T).sh r O) :
      (F) x = (G) x :=
    M.agree_interval V hR hs A hA g hg U hU h (neg_le_self hr.le) hw ha hb
  have hu := M.origin_bounded V hR hs A hA U hU h.ideal
  have hh : (F) O = O := (he (((T).order O (neg_nonpos.mpr hr.le)).trans ((T).zero O).le)
    (((T).zero O).ge.trans ((T).order O hr.le))).trans hu
  let B := (T).tails_bounded O ((T).anchor O)
  let P : (T).Tails O ((J).map O) := by rw [show (J).map O = O from hh]; exact B
  let Q : (T).Tails O ((K).map O) := by rw [show (K).map O = O from hu]; exact B
  refine ⟨hh,hu,P,Q,(T).tangentDist_agree O ((J).rebased_isometry P) ((K).rebased_isometry Q) hr ?_ ?_⟩
  · rw [← Shifted.point_bounded,Shifted.CallMap.rebased_point]
    exact Shifted.Tails.point_congr _ _ hu
  intro b ha hb
  rw [← Shifted.point_bounded,Shifted.CallMap.rebased_point,Shifted.CallMap.rebased_point]
  exact Shifted.Tails.point_congr _ _ (he ha hb)

end
end ZilberPink.Spectrum.Presentation.Scales
