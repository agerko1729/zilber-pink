import ZilberPink.BBTIndexPart
import ZilberPink.BBTIndexVandermonde
import ZilberPink.BBTIndexRational

/-!
# Representing germs over a branch value by controlled global functions
-/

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
