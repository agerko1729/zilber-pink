import ZilberPink.Spectrum.Adelic.Charts

/-!
# Uniform increases of a local price

In §A7 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*, a geometric and a norm bound that persist with
extra factors pass to every local functional. Work in a common
configuration. The additive map may depend on the extra factor,
but both bounds must hold on its entire product format.
-/

namespace ZilberPink.Spectrum
open Local Tensor
noncomputable section
variable {X K : Type*} [Field K] [NumberField K] [Scaling K]
  {m : OrderKind} {W : Config X → ℝ} (F : SpectralFamily K m W) (C : Config X) (v : Places K)

/-- Transform the input into the output, even after tensoring with
any additional array. A zero output needs no logarithmic bound. -/
def UniformAt (A B : Raw C.leg K) (a b : ℝ) : Prop :=
  ∀ D : Raw C.leg K, ∃ L : ((D.times A).Index → K) →+ ((D.times B).Index → K),
    (D.times B).val = L (D.times A).val ∧ ∀ u,
      let U := (D.times A).replace u
      let V := (D.times B).replace (L u)
      (Scaled.placesNorm v).norm V ≤ b * (Scaled.placesNorm v).norm U ∧
      (ofRaw V ≠ 0 → F.prices C (ofRaw V) ≤ F.prices C (ofRaw U) + a)

variable {F C v} {A B : Raw C.leg K} {a b τ : ℝ}

/-- In the original units the geometric increase contributes
`exp a` and the local norm factor contributes `b ^ τ`. -/
theorem UniformAt.character (h : UniformAt F C v A B a b)
    (hw : 0 ≤ W C) (hτ : 0 < τ) (hb : 0 ≤ b)
    (ψ : Character (r (cost (F.eval C) (Scaled.placesNorm v) (τ / (W C + τ))))) :
    (ψ.eval B) ^ (W C + τ) ≤ (ψ.eval A) ^ (W C + τ) * Real.exp a * b ^ τ := by
  let f := F.eval C
  let N : LocalNorm C.leg K := Scaled.placesNorm v
  let w := W C + τ
  let q := τ / w
  let c := Real.exp (a/w) * b^q
  have hf : MonotoneMap (· ≤ ·) f := fun _ _ e => F.mono C _ _ (m.of_le e)
  have hp : 0 < w := add_pos_of_nonneg_of_pos hw hτ
  have hq : 0 < q := div_pos hτ hp
  have hq' : q ≤ 1 := (div_le_one hp).mpr (le_add_of_nonneg_left hw)
  have he : 1-q = W C / w := by
    unfold q
    rw [one_sub_div hp.ne']
    simp [w]
  have hc : 0 ≤ c := mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hb _)
  have geom (U : Raw C.leg K) (hu : 0 < N.norm U) :
      f (ofRaw U) ^ (1-q) = Real.exp (F.prices C (ofRaw U) / w) := by
    have hU : 1 ≤ f (ofRaw U) := by
      simpa using hf _ _ (bounded.one ((nonzero_iff U).mpr ((N.pos U).mp hu)))
    rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hU), he]
    congr 1
    change Real.log (f (ofRaw U)) * (W C / w) = W C * Real.log (f (ofRaw U)) / w
    ring
  have hv := valid_weighted f hf N hq hq'
  have hy : ψ.eval B ≤ c * ψ.eval A := by
    apply ψ.inherits hv hc
    intro D
    obtain ⟨L,hL,hu⟩ := h D
    apply r_map_le _ _ (cost_nonneg f hf N q) L hL hc
    intro u
    let U := (D.times A).replace u
    let V := (D.times B).replace (L u)
    change cost f N q V ≤ c * cost f N q U
    obtain ⟨hn,ha⟩ := hu u
    rcases (N.nonneg V).eq_or_lt with hz | hV
    · rw [cost, ← hz, Real.zero_rpow hq.ne', mul_zero]
      exact mul_nonneg hc (cost_nonneg f hf N q U)
    have hU : 0 < N.norm U := pos_of_mul_pos_right (hV.trans_le hn) hb
    have ht := ha ((nonzero_iff V).mpr ((N.pos V).mp hV))
    have hg := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht hp.le)
    rw [add_div, Real.exp_add] at hg
    have hh := Real.rpow_le_rpow hV.le hn hq.le
    rw [Real.mul_rpow hb hU.le] at hh
    rw [cost, cost, geom V hV, geom U hU]
    exact (mul_le_mul hg hh (Real.rpow_nonneg hV.le _) (by positivity)).trans_eq (by unfold c; ring)
  have hz := Real.rpow_le_rpow (ψ.bounds hv B).1 hy hp.le
  rw [Real.mul_rpow hc (ψ.bounds hv A).1] at hz
  have hs : c^w = Real.exp a * b^τ := by
    unfold c
    rw [Real.mul_rpow (Real.exp_pos _).le (Real.rpow_nonneg hb _),
      Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, div_mul_cancel₀ _ hp.ne',
      ← Real.rpow_mul hb, show q*w = τ from div_mul_cancel₀ _ hp.ne']
  rw [hs] at hz
  exact hz.trans_eq (by unfold w; ring)

end
end ZilberPink.Spectrum

/-!
## Uniform bounds on changes of a placed tensor

Work on arbitrary common charts and allow an arbitrary spectator
at every position. The geometric and norm bounds pass together
to the local logarithmic price, in units independent of the chart.
-/

namespace ZilberPink.Spectrum.Adelic
noncomputable section
open Tensor Local Parity
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} (F : ModularFamily K W)

def Uniform (D E : Config ℂ) (v : Places K) (X : Raw D.leg K) (Y : Raw E.leg K) (a b : ℝ) : Prop :=
  ∀ (C : Config ℂ) (f : D.leg → C.leg) (g : E.leg → C.leg),
    Function.Injective C.point → D.point = C.point ∘ f → E.point = C.point ∘ g →
      UniformAt F C v (Raw.merge f X) (Raw.merge g Y) a b

variable {F} {D E : Config ℂ} {v : Places K} {X : Raw D.leg K} {Y : Raw E.leg K} {a b τ : ℝ}

private theorem on_chart (c : Chart F) (ht : 0 < τ) (hb : 0 ≤ b)
    {A B : Raw c.frame.leg K} (h : UniformAt F c.frame v A B a b) (ψ : c.sample τ) :
    c.value τ ψ v B ≤ c.value τ ψ v A * Real.exp a * b^τ := by
  have hw : 0 ≤ W c.frame := c.width_eq ▸ c.pos.le
  have hc := h.character hw ht hb
  rw [← c.eval_eq, ← c.width_eq] at hc
  exact hc (ψ v)

theorem Uniform.bound (h : Uniform F D E v X Y a b) (ht : 0 < τ) (hb : 0 ≤ b)
    (u : Evaluation F τ) :
    u.val.val E v Y ≤ u.val.val D v X * Real.exp a * b^τ := by
  refine inherit F τ (isClosed_le (continuous_coordinate E v Y)
    (((continuous_coordinate D v X).mul continuous_const).mul continuous_const))
    (sites D ∪ sites E) ?_ u
  rintro p ⟨c,ψ,hc,_,he⟩
  obtain ⟨f,hf⟩ := Covers.factors F hc (D:=D) (fun i => Finset.mem_union_left _ (inside_sites D i))
  obtain ⟨g,hg⟩ := Covers.factors F hc (D:=E) (fun i => Finset.mem_union_right _ (inside_sites E i))
  change p.val E v Y ≤ p.val D v X * Real.exp a * b^τ
  rw [he D f hf,he E g hg]
  exact on_chart c ht hb (h _ f g c.distinct hf hg) ψ

end
end ZilberPink.Spectrum.Adelic

/-!
## Moving the legs of a tensor at every place

For the uniform estimate of §A7 of OpenAI, *Adelic comparison for
tensors and Hodge filtrations*, separate the moving indices from
all spectator indices. Regrouping the resulting array preserves
its local norm and identifies the geometric prices. Transport
costs nothing on the stationary spectator indices.
-/

namespace ZilberPink.Spectrum.Adelic
open Tensor Local
noncomputable section
variable {ι κ : Type} {K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] (D : Raw κ K) (T : Raw ι K) (f : ι → κ)

private def unpack (j : κ) :
    (D.times (Raw.merge f T)).site j ≃ (Raw.merge (Sum.elim id f) (D.external T)).site j where
  toFun q
    | ⟨.inl i,h⟩ => (congrArg D.site h.symm).mp q.1
    | ⟨.inr i,h⟩ => q.2 ⟨i,h⟩
  invFun p := (p ⟨.inl j,rfl⟩,fun i => p ⟨.inr i,i.2⟩)
  left_inv _ := rfl
  right_inv p := by
    funext a
    rcases a with ⟨i|i,h⟩
    · change i = j at h
      subst i
      rfl
    · rfl

private def indices : (D.times (Raw.merge f T)).Index ≃ (D.external T).Index :=
  (Equiv.piCongrRight (unpack D T f)).trans (Raw.mergeIndex (Sum.elim id f) (D.external T))

private theorem regroup (u : (D.external T).Index → K) :
    ((D.times (Raw.merge f T)).replace (u ∘ indices D T f)).Relabel
      (Raw.merge (Sum.elim id f) ((D.external T).replace u)) :=
  ⟨unpack D T f,fun _ => rfl⟩

variable [Nontrivial ι] [NumberField K] [Scaling K] {W : Config ℂ → ℝ} (F : ModularFamily K W)
    (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
include hw hd

theorem Uniform.move (x y : ι → ℂ) (T : Raw ι K) (v : Places K) :
    Uniform F (Config.of x) (Config.of y) v T T
      (∑ i, dist (y i) (x i) * Real.log (Fintype.card (T.site i))) 1 := by
  intro C f g _ hf hg D
  let I := indices D T f
  let J := indices D T g
  let L : ((D.times (Raw.merge f T)).Index → K) →+ ((D.times (Raw.merge g T)).Index → K) :=
    { toFun := fun u => u ∘ I.symm ∘ J, map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨L,?_,fun u => ?_⟩
  · funext p
    change (D.external T).val (J p) = (D.external T).val (I (I.symm (J p)))
    rw [I.apply_symm_apply]
  let Z := (D.external T).replace (u ∘ I.symm)
  let U := (D.times (Raw.merge f T)).replace u
  let V := (D.times (Raw.merge g T)).replace (L u)
  have hU : U.Relabel (Raw.merge (Sum.elim id f) Z) := by
    have he : (u ∘ I.symm) ∘ I = u := funext fun p => congrArg u (I.symm_apply_apply p)
    unfold U
    rw [← he]
    exact regroup D T f (u ∘ I.symm)
  have hV : V.Relabel (Raw.merge (Sum.elim id g) Z) := regroup D T g (u ∘ I.symm)
  let N : LocalNorm C.leg K := Scaled.placesNorm v
  constructor
  · change N.norm V ≤ 1 * N.norm U
    rw [hV.elim (N.reindex _ _),hU.elim (N.reindex _ _),one_mul]
    cases v with
    | inl w => simp only [N,Scaled.placesNorm,LocalNorm.archimedean_merge,le_refl]
    | inr w => simp only [N,Scaled.placesNorm,LocalNorm.maximum_merge,le_refl]
  intro _
  change F.prices C (ofRaw V) ≤ F.prices C (ofRaw U) + _
  letI : Nontrivial (C.leg ⊕ ι) :=
    ⟨⟨.inl (Classical.arbitrary C.leg),.inr (Classical.arbitrary ι),by simp⟩⟩
  let P := C.point ∘ Sum.elim id f
  let Q := C.point ∘ Sum.elim id g
  have he (r : ι → C.leg) :
      F.prices C (ofRaw (Raw.merge (Sum.elim id r) Z)) =
        F.prices (Config.of (C.point ∘ Sum.elim id r)) (ofRaw Z) :=
    (F.compatible (Config.of (C.point ∘ Sum.elim id r)) C (Sum.elim id r) rfl (ofRaw Z)).symm
  rw [Tensor.eq_iff.mpr hV.same,Tensor.eq_iff.mpr hU.same,he,he]
  apply sub_le_iff_le_add'.mp
  refine ((le_abs_self _).trans (F.transport hw Z Q P)).trans_eq ?_
  rw [Fintype.sum_sum_type]
  change x = C.point ∘ f at hf
  change y = C.point ∘ g at hg
  simp only [hd,P,Q,Function.comp_apply,Sum.elim_inl,Sum.elim_inr,dist_self,zero_mul,Finset.sum_const_zero,
    zero_add,hf,hg]
  rfl

theorem Evaluation.move {τ : ℝ} (ht : 0 < τ) (u : Evaluation F τ)
    (x y : ι → ℂ) (T : Raw ι K) (v : Places K) :
    u.val.val (Config.of y) v T ≤ u.val.val (Config.of x) v T *
      Real.exp (∑ i, dist (y i) (x i) * Real.log (Fintype.card (T.site i))) := by
  simpa only [Real.one_rpow,mul_one] using (Uniform.move F hw hd x y T v).bound ht zero_le_one u

end
end ZilberPink.Spectrum.Adelic
