import ZilberPink.ComparableEndsKeep
import ZilberPink.MovingTestStability
import ZilberPink.MovingTestRank

/-!
# Hodge tests on limits rescaled modulo lower weights

The moving limiting flag has constant projected rank. A vector
arbitrarily close to the moving step therefore passes a limiting
test whenever its projection, possibly rescaled, converges.
-/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Filter Set Module WeightDescent
open scoped Topology Matrix.Norms.Elementwise

variable {α : Type} {l : Filter α} [l.NeBot] {r : ℕ} {M B : Mat r} (D : Chains M)
    {a : Fin r → ℤ} {p w : ℤ} {f b : α → Vec r}

def Tests (D : Chains M) (l : Filter α) (a : Fin r → ℤ) (B : Mat r) (p : ℤ) (f : α → Vec r) : Prop :=
  ∀ j : ℤ, j < 0 → ∀ (s : α → ℝ) (c : ℝ), Tendsto s l (𝓝 c) → ∀ v,
    Tendsto (fun x => s x • D.keep j (f x)) l (𝓝 v) → v ∈ stepSpace a B p ⊔ D.level j

private theorem limit_mem {S : Submodule ℂ (Vec r)} {F : α → Vec r →L[ℂ] Vec r}
    {A : Vec r →L[ℂ] Vec r} (hA : ∀ u, A u ∈ S) (hF : Tendsto F l (𝓝 A))
    (hr : ∀ᶠ x in l, finrank ℂ (F x).toLinearMap.range ≤ finrank ℂ A.toLinearMap.range)
    {u : α → Vec r} {v : Vec r} (hv : Tendsto (fun x => F x (u x)) l (𝓝 v)) : v ∈ S := by
  obtain ⟨T,hT⟩ := S.exists_isCompl
  let P := (T.projection S hT.symm).toContinuousLinearMap
  have hp (v : Vec r) : P v = 0 ↔ v ∈ S := Submodule.projection_apply_eq_zero_iff hT.symm
  apply (hp v).mp
  by_contra hn
  have he : 0 < ‖P v‖ / (1+‖v‖) := div_pos (norm_pos_iff.mpr hn) (by positivity)
  have ha := small_on_nearby_range A P (fun u => (hp _).mpr (hA u)) he
  have ht := le_of_tendsto_of_tendsto ((P.continuous.tendsto v).comp hv).norm (hv.norm.const_mul (‖P v‖ / (1+‖v‖)))
    ((hF.eventually ha).and hr |>.mono fun x h => h.1 h.2 (u x))
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at ht
  nlinarith only [ht,norm_pos_iff.mpr hn]

theorem LimitFiltration.tests {F : α → Mat r} (h : D.LimitFiltration w a B)
    (hF : Tendsto F l (𝓝 B)) (hl : ∀ᶠ x in l, D.LimitFiltration w a (F x))
    (hb : ∀ᶠ x in l, b x ∈ step a (F x) p) (he : Tendsto (fun x => f x-b x) l (𝓝 0)) :
    D.Tests l a B p f := by
  intro j hj s c hs v hv
  let A := fun T => (D.keep j).comp (projectStep a p T)
  have hc : ContinuousAt A B := continuousAt_const.clm_comp (analytic_projectStep a p h.det).continuousAt
  have ha (u) : A B u ∈ stepSpace a B p ⊔ D.level j :=
    (D.keep_mem_iff le_sup_right).mpr (Submodule.mem_sup_left (FixedPart.projection_mem ..))
  have hr (T : Mat r) (hd : T.det ≠ 0) :
      (finrank ℂ (A T).toLinearMap.range : ℤ) = Filtered.rank (D.level j) (stepSpace a T p) :=
    rank_projectStep a p hd (D.keep j).toLinearMap
  have hR : ∀ᶠ x in l, finrank ℂ (A (F x)).toLinearMap.range ≤ finrank ℂ (A B).toLinearMap.range := by
    filter_upwards [hF.eventually (h.rank_eq D hj.le p),hl] with x hx hl
    have hh := (hr _ hl.det).trans ((hx hl).trans (hr _ h.det).symm)
    omega
  apply limit_mem (F := fun x => A (F x)) (u := fun x => s x • b x) ha (hc.tendsto.comp hF) hR
  have ht := hv.sub (hs.smul (((D.keep j).continuous.tendsto _).comp he))
  rw [map_zero,smul_zero,sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hl,hb] with x hl hb
  have h₀ : projectStep a p (F x) (b x) = b x := SplitAnalytic.projector_fixes a _ hl.det p hb
  change s x • D.keep j (f x) - s x • D.keep j (f x - b x) = A (F x) (s x • b x)
  rw [map_sub,smul_sub,sub_sub_cancel,show A (F x) (s x • b x) = s x • A (F x) (b x) from
    ((A (F x)).restrictScalars ℝ).map_smul _ _]
  exact congrArg (fun u => s x • D.keep j u) h₀.symm

end ZilberPink.Coordinates.WeightEstimate.Chains
