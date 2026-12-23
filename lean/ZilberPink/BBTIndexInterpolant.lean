import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Algebra.Polynomial.Eval.Defs
import ZilberPink.BBTIndexTrace
import ZilberPink.BBTIndexVandermonde
import ZilberPink.BBTIndexGrowth

/-!
# Representing germs over a branch value by controlled global functions
-/

/-!
## Taking the constant and principal part at one finite pole
-/

namespace ZilberPink.RiemannCover.LineProjection

open Polynomial Filter
open scoped Topology

variable {f : ℂ → ℂ} {c : ℂ}

theorem exists_part (h : MeromorphicAt f c) :
    ∃ (p : Polynomial ℂ) (g : ℂ → ℂ), AnalyticAt ℂ g c ∧ g c = 0 ∧
      ∀ᶠ z in 𝓝[≠] c, f z = p.eval (z-c)⁻¹ + g z := by
  obtain ⟨n,hn⟩ := h
  induction n generalizing f with
  | zero =>
    have hf : AnalyticAt ℂ f c := by simpa using hn
    exact ⟨C (f c),fun z => f z - f c,hf.sub analyticAt_const,sub_self _,.of_forall fun _ => by simp⟩
  | succ n ih =>
    have hh : AnalyticAt ℂ (fun z => (z-c)^n • ((z-c) * f z)) c := by
      simpa only [pow_succ,smul_eq_mul,mul_assoc] using hn
    obtain ⟨p,g,⟨u,hu⟩,hg,he⟩ := ih hh
    let k := dslope g c
    have hk : AnalyticAt ℂ k c := ⟨_,hu.has_fpower_series_dslope_fslope⟩
    refine ⟨X * p + C (k c),fun z => k z - k c,hk.sub analyticAt_const,sub_self _,?_⟩
    filter_upwards [he,eventually_mem_nhdsWithin] with z hz hn
    have hn' : z - c ≠ 0 := sub_ne_zero.mpr hn
    have he' : (z - c) * k z = g z := by simpa [k,hg] using sub_smul_dslope g c z
    rw [eval_add,eval_mul,eval_X,eval_C,add_assoc,add_sub_cancel]
    apply mul_left_cancel₀ hn'
    rw [mul_add,← mul_assoc,mul_inv_cancel₀ hn',one_mul,he']
    exact hz

end ZilberPink.RiemannCover.LineProjection

/-!
## Growth of a continuous function given off one fiber by a Laurent polynomial
-/

namespace ZilberPink.RiemannCover.LineProjection
open Set Filter Metric
open scoped Topology
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {B : LineProjection Ω} {f F : Ω → ℂ} {c : ℂ}
    {n : ℕ} {q : Fin n → Polynomial ℂ}

theorem controlled_of_laurent (h : B.Controlled f) (hc : c ∈ B.P)
    (hF : ∀ x, B.j x = c → ContinuousAt F x)
    (he : ∀ x, B.j x ≠ c → F x = ∑ i, f x ^ i.val * (q i).eval (B.j x - c)⁻¹) :
    B.Controlled F := by
  have ho (x : Ω) (hx : B.j x ≠ c) : ∀ᶠ y in 𝓝 x, B.j y ≠ c :=
    B.proper.continuous.continuousAt.eventually_ne hx
  have cont : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : B.j x = c
    · exact hF x hx
    have h₁ : ContinuousAt (fun y => ∑ i, f y ^ i.val * (q i).eval (B.j y - c)⁻¹) x :=
      tendsto_finsetSum _ fun i _ => (h.continuous.continuousAt.pow _).mul
        ((q i).continuous.continuousAt.comp_of_eq
          ((B.proper.continuous.continuousAt.sub continuousAt_const).inv₀ (sub_ne_zero.mpr hx)) rfl)
    exact h₁.congr_of_eventuallyEq ((ho x hx).mono fun y hy => he y hy)
  refine ⟨cont,fun x hx => ?_,?_⟩
  · have hn : B.j x ≠ c := fun hz => hx (hz.symm ▸ hc)
    obtain ⟨g,hg,he'⟩ := h.germ x hx
    refine ⟨fun z => ∑ i, g z ^ i.val * (q i).eval (z - c)⁻¹,?_,?_⟩
    · exact Finset.analyticAt_fun_sum _ fun i _ => (hg.pow _).mul
        (((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.mpr hn)).aeval_polynomial (q i))
    filter_upwards [he',ho x hn] with y hy hy'
    rw [he y hy',hy]
    rfl
  let w := fun y => if ‖B.j y-c‖ ≤ 1 then 0 else (B.j y - c)⁻¹
  have hw : Grows B.j w := Grows.of_bound (C := 1) (N := 0) fun y => by
    simp only [w,pow_zero,mul_one]
    split
    · simp
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge ‹_›))
  obtain ⟨M,d,hM,hm⟩ := Grows.sum Finset.univ fun i _ => (h.growth.pow i.val).mul (hw.eval (q i))
  obtain ⟨D,hD⟩ := (B.proper.isCompact_preimage (isCompact_closedBall c 1)).bddAbove_image cont.norm.continuousOn
  refine ⟨max M D,d,le_max_of_le_left hM,fun x => ?_⟩
  by_cases hx : ‖B.j x - c‖ ≤ 1
  · have ht : B.j x ∈ closedBall c 1 := by simpa [dist_eq_norm] using hx
    exact ((hD ⟨x,ht,rfl⟩).trans (le_max_right M D)).trans
      (le_mul_of_one_le_right (le_max_of_le_left hM) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))))
  rw [he x (by intro he';simp [he'] at hx),← show w x = (B.j x-c)⁻¹ from if_neg hx]
  exact (hm x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (by positivity))

end
end ZilberPink.RiemannCover.LineProjection

/-! ## Interpolation across a finite fiber -/

namespace ZilberPink.RiemannCover.LineProjection
open Set Function Filter PathCover
open scoped Topology
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] [T2Space Ω] {B : LineProjection Ω} {f v : Ω → ℂ} {c : ℂ}

theorem NearFiber.interpolant (h : B.NearFiber c v) (hc : c ∈ B.P) (hf : B.Controlled f)
    {s : punctured B.P} (hi : Injective (f ∘ Subtype.val ∘ B.sheets.list s)) :
    ∃ F : Ω → ℂ, B.Controlled F ∧ (∀ x, B.j x = c → F x = v x) ∧
      ∃ g : B.sheets.I → ℂ → ℂ, (∀ i, AnalyticAt ℂ (g i) c) ∧
        ∀ᶠ t in 𝓝 c, ∀ x, B.j x = t → v x = F x + ∑ i, f x ^ i.val * g i t := by
  obtain ⟨a,ha,he⟩ := h.interpolate hf hi
  choose p g hg hz hp using fun i => exists_part (ha i)
  let F := fun x => if B.j x = c then v x else ∑ i, f x ^ i.val * (p i).eval (B.j x - c)⁻¹
  have hc' (x : Ω) (hx : B.j x = c) : F x = v x := if_pos hx
  have he' : ∀ᶠ t in 𝓝 c, ∀ x, B.j x = t → v x = F x + ∑ i, f x ^ i.val * g i t := by
    filter_upwards [eventually_nhdsWithin_iff.mp (he.and (eventually_all.mpr hp))] with t ht x hx
    by_cases htc : t = c
    · subst t
      simp [hc' x htc,htc,hz]
    obtain ⟨h₁,h₂⟩ := ht htc
    rw [h₁ x hx,show F x = _ from if_neg (hx.trans_ne htc)]
    simp only [hx,h₂,mul_add,Finset.sum_add_distrib]
  refine ⟨F,controlled_of_laurent (q := p) hf hc ?_ (fun _ hx => if_neg hx),hc',g,hg,he'⟩
  intro x hx
  let R := fun y => ∑ i, f y ^ i.val * g i (B.j y)
  have hR : ContinuousAt R x := tendsto_finsetSum _ fun i _ =>
    (hf.continuous.continuousAt.pow _).mul ((hg i).continuousAt.comp_of_eq B.proper.continuous.continuousAt hx)
  apply ((h x hx).1.sub hR).congr_of_eventuallyEq
  filter_upwards [(B.proper.continuous.tendsto x).eventually (hx.symm ▸ he')] with y hy
  exact eq_sub_iff_add_eq.mpr (hy y rfl).symm

end
end ZilberPink.RiemannCover.LineProjection
