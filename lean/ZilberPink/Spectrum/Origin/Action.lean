import ZilberPink.Spectrum.Origin.Operators
import ZilberPink.Spectrum.Origin.Rebase
import ZilberPink.Spectrum.Origin.SingularValues
import ZilberPink.Spectrum.Origin.SparseAction
import ZilberPink.Spectrum.Origin.WeakLimit
import ZilberPink.Spectrum.Origin.Wires

/-!
# The relative law of an invertible change at the origin

The displacement in the completion is controlled by the
second moment of the scaled log singular values. Some second
moment can be lost in the limit. See §B3 of OpenAI, *Adelic
comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Scales
open Origin Filter Transport
open scoped Topology
noncomputable section
variable {α : Type*} {L : Ultrafilter α} (M : Scales (L : Filter α))

private theorem cloud_decay :
    Tendsto (fun i => (∑ j, |(M.P i).h j|) + (M.P i).τ/2) (L : Filter α) (𝓝 0) := by
  obtain ⟨C,h⟩ := M.sizes
  have ht : Tendsto (fun i => (C+1/2) / Real.sqrt (M.B i)) (L : Filter α) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp M.large)
  refine squeeze_zero' (Eventually.of_forall fun i => ?_) (h.mono fun i hi => ?_) ht
  · exact add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (half_pos (M.P i).positive).le
  · exact (add_le_add hi.2.2 (div_le_div_of_nonneg_right hi.1 (by norm_num : (0:ℝ) ≤ 2))).trans_eq
      (by ring)

variable (V : α → Type) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    {R : ℝ} (hR : 0 < R) (hs : ∀ i, M.s i = Fintype.card (V i) * R)
    (A : Family M V) (hA : ∀ᶠ i in (L : Filter α), (M.P i).Neutral (A.sys i))
    (g : ∀ i, Matrix (V i) (V i) ℂ) (hg : ∀ i, (g i).det ≠ 0)
local notation "T" => M.shifted V hR hs
local notation "O" => Calculus.point (M.calculus V) A
local notation "B" => A.change g hg
local notation "Y" => Calculus.point (M.calculus V) B
local notation "E" => fun i => singularLaw (g i) (Data.τ (M.P i)/R)
local notation "l" => (L : Filter α)

include hA in
theorem origin_call (t : ℝ) :
    (T).call O Y t = Asymptotic.mk l (fun i => ((E) i).test false t) := by
  rw [Shifted.call_neg]
  change (M.calculus V).value (O ⊔ (M.action V).iso (R*(-t)) Y) - (M.calculus V).value O = _
  rw [Calculus.Action.iso_point]
  change (A.join ((B).shift (R*(-t)))).value - A.value = _
  unfold Family.value
  rw [← map_sub]
  apply (Asymptotic.mk_eq _ _ _).mpr
  have ht := ((M.cloud_decay).mul_const (Real.log 2)).div_const R
  rw [zero_mul,zero_div] at ht
  refine squeeze_zero_norm' (hA.mono fun i hi => ?_) ht
  rw [Real.norm_eq_abs,Pi.sub_apply,Family.original,Family.original,← sub_div,hs]
  exact hi.call_error (g i) (hg i) R t hR

theorem origin_mean :
    (T).v Y - (T).v O = Asymptotic.mk l (fun i => ((E) i).mean) := by
  change (B).value - A.value = _
  rw [Family.value_change,add_sub_cancel_left]
  apply congrArg (Asymptotic.mk l)
  funext i
  rw [singularLaw_mean _ _ (hg i),hs]
  ring

variable {C : ℝ} (h : ∀ᶠ i in (L : Filter α), (singularLaw (g i) ((M.P i).τ/R)).second ≤ C)
include hA h

/-- The empirical measures converge weakly to the actual law
from the origin to its image. The squared displacement needs
only an upper bound on the second moments. -/
theorem origin_law :
    ∃ H : (T).Tails O Y, let o := ((T).tails_bounded O ((T).anchor O)).point
      dist o H.point ^ 2 ≤ limsup (fun i => ((E) i).second) l ∧
      Tendsto (fun i => ((E) i).pm) l (𝓝 (((T).laws O).law o H.point).pm) := by
  obtain ⟨H,h₁,h₂⟩ := (T).limit_component O Y h
    (M.origin_call V hR hs A hA g hg) (M.origin_mean V hR hs A g hg)
  exact ⟨H,h₁,Law.weak_of_test_limit h h₂⟩

/-- The perturbation need not tend to zero in operator norm.
A negligible rank fraction suffices under the same moment bound. -/
theorem origin_sparse
    (hr : Tendsto (fun i => (g i-1).rank / (Fintype.card (V i) : ℝ)) l (𝓝 0)) :
    ∀ u : (T).Bounded O, Family.changeMap g hg u.val = u.val := by
  obtain ⟨H,_,ht⟩ := M.origin_law V hR hs A hA g hg h
  let K := (T).tails_bounded O ((T).anchor O)
  have hv : StrictMono (T).v := (M.calculus V).value_strictMono
  have he : H.point = K.point := sparse_point g (fun i => (M.P i).τ/R) h hr ((T).laws O)
    (fun b s => Law.test_limit h ht b s)
  have ho : Family.changeMap g hg O = O := H.eq_of_point_eq K hv he
  have hr' : Tendsto (fun i => (g i-1).rank / M.s i) l (𝓝 0) := by
    simpa only [hs,div_div,zero_div] using hr.div_const R
  rintro ⟨x,a,b,ha,hb⟩
  exact M.change_sparse V g hg hr' ho ha hb

theorem origin_sparse_tails
    (hr : Tendsto (fun i => (g i-1).rank / (Fintype.card (V i) : ℝ)) l (𝓝 0))
    {x : (M.calculus V).Space} (hx : (T).Tails O x) :
    Family.changeMap g hg x = x :=
  (M.changeOutputs V hR hs g hg).fixes_of_bounded (M.calculus V).value_strictMono
    (M.origin_sparse V hR hs A hA g hg h hr) hx

local notation "F" => M.changeOutputs V hR hs g hg

/-- One isometry on the original completion, including unbounded
points. The law at the origin identifies the displacement. -/
theorem origin_action :
    ∃ (H : (T).Tails O Y) (f : (T).Complete O ≃ᵢ (T).Complete O),
      let o := (T).includePoint O ((T).anchor O)
      f o = H.point ∧
      (∀ x (K : (T).Tails O x), f K.point = (H.trans ((F).tails K)).point) ∧
      (∀ x y, ((T).laws O).law (f x) (f y) = ((T).laws O).law x y) ∧
      dist o (f o) ^ 2 ≤ limsup (fun i => ((E) i).second) l ∧
      Tendsto (fun i => ((E) i).pm) l (𝓝 (((T).laws O).law o (f o)).pm) ∧
      (Tendsto (fun i => (g i-1).rank / (Fintype.card (V i) : ℝ)) l (𝓝 0) → ∀ x, f x = x) := by
  obtain ⟨H,hd,hw⟩ := M.origin_law V hR hs A hA g hg h
  change (T).Tails O ((F).map O) at H
  let f := (F).rebasedEquiv H (Family.changeMap_surjective g hg)
  have ef (u) : f u = (F).rebased H u := (F).rebasedEquiv_apply H _ u
  have he : f ((T).includePoint O ((T).anchor O)) = H.point := by
    rw [ef,← (T).point_bounded,(F).rebased_point]
    exact Shifted.Tails.point_eq _ H
  rw [(T).point_bounded] at hd hw
  refine ⟨H,f,he,?_,?_,?_,?_,?_⟩
  · intro x K
    rw [ef,(F).rebased_point]
    exact Shifted.Tails.point_eq _ _
  · intro x y
    rw [ef,ef,(F).rebased_law]
  · rwa [he]
  · rwa [he]
  intro hr u
  exact (ef u).trans ((F).rebased_fixed H (M.origin_sparse V hR hs A hA g hg h hr) u)

omit h in
/-- Vanishing displacement at the origin does not force the
whole action to be trivial. It preserves the calls to the
origin for every operand, even one without tail estimates. -/
theorem origin_stable
    (hz : Tendsto (fun i => ((E) i).second) l (𝓝 0)) :
    Family.changeMap g hg O = O ∧
      ∀ x t, (T).call O ((F).map x) t = (T).call O x t ∧
        (T).call ((F).map x) O t = (T).call x O t := by
  have hb := (hz.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))).mono fun _ h => h.le
  obtain ⟨H,hd,_⟩ := M.origin_law V hR hs A hA g hg hb
  let K := (T).tails_bounded O ((T).anchor O)
  rw [hz.limsup_eq] at hd
  have he : K.point = H.point := dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _)))
  have h₀ : (F).map O = O := H.eq_of_point_eq K (M.calculus V).value_strictMono he.symm
  refine ⟨h₀,fun x t => ?_⟩
  simpa only [h₀] using And.intro ((F).call O x t) ((F).call x O t)

include hR hs
omit h in
/-- At an admissible packet reading the gate and its inverse have
uniform short-path estimates. The constant may depend on the outer
parameter. Work here at fixed outer parameter and replica count. -/
theorem packet_stable {K : Type} [Field K] (W : ∀ i, Matrix (V i) (V i) K)
    (v : α → NumberField.InfinitePlace K) {D : ℝ} (he : ∀ᶠ i in l, g i = (W i).map (v i).embedding)
    (hp : ∀ᶠ i in l, (W i).det ≠ 0 ∧ ∃ j : K →+* ℂ, NumberField.InfinitePlace.mk j = v i ∧
      ∃ (u : ℝ) (p q : Matrix (V i) (V i) ℂ),
        CauchyGate.Approx u D p ((W i).map j) ∧ CauchyGate.Approx u D q (((W i)⁻¹).map j)) :
    Family.changeMap g hg O = O := by
  obtain ⟨_,hb⟩ := M.sizes
  have ht : Tendsto (fun i => (M.P i).τ) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun i => (M.P i).positive.le) (hb.mono fun _ hi => hi.1)
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp M.large))
  have hu := ht.div_const R
  rw [zero_div] at hu
  have hd := approx_second_zero W v hu hp
  have hz : Tendsto (fun i => ((E) i).second) l (𝓝 0) := by
    refine hd.congr' ?_
    filter_upwards [he] with i hi
    exact congrArg (fun a => (singularLaw a ((M.P i).τ/R)).second) hi.symm
  exact (M.origin_stable V hR hs A hA g hg hz).1

end
end ZilberPink.Spectrum.Presentation.Scales
