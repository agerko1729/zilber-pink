import ZilberPink.Spectrum.Adelic.Charts

/-!
# Algebraic rules for limits of charts

Grouping a tensor twice preserves its coefficients up to
bijective relabeling on each fiber. This gives compatibility
on finite charts. Compatibility and the multiplicative rules
are closed conditions in the topology of pointwise convergence.
-/

namespace ZilberPink.Spectrum.Raw.Relabel
noncomputable section
variable {ι κ υ : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ] {K : Type*}

theorem merge_comp [Fintype κ] [DecidableEq υ] (f : ι → κ) (g : κ → υ) (T : Raw ι K) :
    (Raw.merge g (Raw.merge f T)).Relabel (Raw.merge (g ∘ f) T) := by
  let e (k : υ) : (Raw.merge g (Raw.merge f T)).site k ≃ (Raw.merge (g ∘ f) T).site k :=
    { toFun := fun x i => x ⟨f i, i.property⟩ ⟨i,rfl⟩
      invFun := fun y j i => y ⟨i,(congrArg g i.property).trans j.property⟩
      left_inv := by
        intro x
        funext j i
        obtain ⟨j,hj⟩ := j
        obtain ⟨i,hi⟩ := i
        change f i = j at hi
        subst j
        rfl
      right_inv := fun _ => rfl }
  exact ⟨e,fun _ => rfl⟩

theorem merge {T S : Raw ι K} (h : T.Relabel S) (f : ι → κ) :
    (Raw.merge f T).Relabel (Raw.merge f S) := by
  obtain ⟨e,he⟩ := h
  exact ⟨fun j => Equiv.piCongrRight (fun i : {i // f i = j} => e i), fun x => he (fun i => x (f i) ⟨i,rfl⟩)⟩

variable [Field K]

theorem merge_times (f : ι → κ) (T S : Raw ι K) :
    (Raw.merge f (T.times S)).Relabel ((Raw.merge f T).times (Raw.merge f S)) :=
  ⟨fun j => Equiv.arrowProdEquivProdArrow {i // f i = j}
    (fun i => T.site i) (fun i => S.site i),fun _ => rfl⟩

theorem merge_one (f : ι → κ) : (Raw.merge f (Raw.one : Raw ι K)).Relabel Raw.one :=
  ⟨fun j => Equiv.ofUnique ({i // f i = j} → Unit) Unit,fun _ => rfl⟩

end
end ZilberPink.Spectrum.Raw.Relabel

namespace ZilberPink.Spectrum.Adelic
open Tensor Local
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}

namespace Chart
variable (c : Chart F) (ht : 0 < τ) (ψ : c.sample τ) (v : Places K)
include ht

theorem value_relabel {T S : Raw c.frame.leg K} (h : T.Relabel S) :
    c.value τ ψ v T = c.value τ ψ v S := by
  have hv := valid_weighted c.eval c.mono (Scaled.placesNorm v) (c.q_pos τ ht) (c.q_lt τ ht).le
  unfold value
  rw [(ψ v).relabel hv h]

theorem value_times (T S : Raw c.frame.leg K) :
    c.value τ ψ v (T.times S) = c.value τ ψ v T * c.value τ ψ v S := by
  have hv := valid_weighted c.eval c.mono (Scaled.placesNorm v) (c.q_pos τ ht) (c.q_lt τ ht).le
  unfold value
  rw [(ψ v).times, Real.mul_rpow ((ψ v).bounds hv T).1 ((ψ v).bounds hv S).1]

theorem value_scale (T : Raw c.frame.leg K) (b : K) :
    c.value τ ψ v {T with val := fun i => b*T.val i} = Scaled.placesAbs v b ^ τ * c.value τ ψ v T := by
  let N := Scaled.placesNorm (ι:=c.frame.leg) v
  let P := weightedPrice c.eval c.mono N (c.q_pos τ ht) (c.q_lt τ ht).le (ψ v) (mask_places v)
  change P.val {T with val := fun i => b*T.val i} ^ (c.w+τ) = _ * P.val T ^ (c.w+τ)
  rw [P.scale, Real.mul_rpow (Real.rpow_nonneg (N.a.nonneg b) _) (P.nonneg T),
    ← Real.rpow_mul (N.a.nonneg b), c.q_mul τ ht]
  simp only [N,Scaled.placesNorm_a]

end Chart

namespace Evaluation
variable (U : Evaluation F τ)

private theorem inherit_eq (D : Config ℂ) {P Q : Book K → ℝ}
    (hp : Continuous P) (hq : Continuous Q)
    (h : ∀ (c : Chart F) (ψ : c.sample τ) (f : D.leg → c.frame.leg),
      D.point = c.frame.point ∘ f → ∀ u, Realizes F τ u c ψ → P u = Q u) :
    P U.val.val = Q U.val.val := by
  refine inherit F τ (isClosed_eq hp hq) (sites D) ?_ U
  rintro u ⟨c,ψ,hc,_,hu⟩
  obtain ⟨f,hf⟩ := hc.factors F (inside_sites D)
  exact h c ψ f hf u.val hu

variable (ht : 0 < τ)
include ht

/-- Compatible grouping of sites, with no injectivity hypothesis. -/
theorem place {D C : Config ℂ} (f : D.leg → C.leg) (h : D.point = C.point ∘ f)
    (v : Places K) (T : Raw D.leg K) :
    U.val.val D v T = U.val.val C v (Raw.merge f T) := by
  refine U.inherit_eq C (continuous_coordinate D v T) (continuous_coordinate C v (Raw.merge f T)) ?_
  intro c ψ g hg u hu
  have hf : D.point = c.frame.point ∘ (g ∘ f) := by rw [h,hg,Function.comp_assoc]
  rw [hu D _ hf,hu C _ hg]
  exact (c.value_relabel ht ψ v (Raw.Relabel.merge_comp f g T)).symm

theorem relabel (D : Config ℂ) (v : Places K) {T S : Raw D.leg K} (h : T.Relabel S) :
    U.val.val D v T = U.val.val D v S := by
  refine U.inherit_eq D (continuous_coordinate D v T) (continuous_coordinate D v S) ?_
  intro c ψ f hf u hu
  rw [hu D _ hf,hu D _ hf]
  exact c.value_relabel ht ψ v (h.merge f)

theorem one (D : Config ℂ) (v : Places K) : U.val.val D v .one = 1 := by
  refine U.inherit_eq D (continuous_coordinate D v .one) continuous_const ?_
  intro c ψ f hf u hu
  rw [hu D _ hf, c.value_relabel ht ψ v (Raw.Relabel.merge_one f), Chart.value, (ψ v).one, Real.one_rpow]

theorem times (D : Config ℂ) (v : Places K) (T S : Raw D.leg K) :
    U.val.val D v (T.times S) = U.val.val D v T * U.val.val D v S := by
  refine U.inherit_eq D (continuous_coordinate D v (T.times S))
    ((continuous_coordinate D v T).mul (continuous_coordinate D v S)) ?_
  intro c ψ f hf u hu
  change u D v (T.times S) = u D v T * u D v S
  rw [hu D _ hf,hu D _ hf,hu D _ hf, c.value_relabel ht ψ v (Raw.Relabel.merge_times f T S)]
  exact c.value_times ht ψ v _ _

theorem scale (D : Config ℂ) (v : Places K) (T : Raw D.leg K) (b : K) :
    U.val.val D v {T with val := fun i => b*T.val i} = Scaled.placesAbs v b ^ τ * U.val.val D v T := by
  let S := {T with val := fun i => b*T.val i}
  refine U.inherit_eq D (continuous_coordinate D v S)
    (continuous_const.mul (continuous_coordinate D v T)) ?_
  intro c ψ f hf u hu
  change u D v S = Scaled.placesAbs v b ^ τ * u D v T
  rw [hu D _ hf,hu D _ hf]
  exact c.value_scale ht ψ v (Raw.merge f T) b

end Evaluation

end
end ZilberPink.Spectrum.Adelic
