import ZilberPink.ResolutionLift
import ZilberPink.ResolutionCompare

/-!
# Simultaneous resolution from the scalar statement
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section

variable {d : ℕ} {F : Ultrafilter (Vec d)} (hF : (F : Filter (Vec d)) ≤ 𝓝 0)

include hF in
theorem Resolves.many (h : Resolves d) {ι : Type} [Finite ι]
    (a : ι → Vec d → ℂ) (ha : ∀ i, AnalyticAt ℂ (a i) 0) :
    ∃ C : Chart d F 0, (∀ i, Simple (a i ∘ C.g)) ∧
      (∀ i, (∃ᶠ x in 𝓝 0, a i x ≠ 0) → Normal (a i ∘ C.g)) := by
  classical
  letI := Fintype.ofFinite ι
  let T := Finset.univ.filter fun i => ∃ᶠ x in 𝓝 0, a i x ≠ 0
  have he (i) : i ∈ T ↔ ∃ᶠ x in 𝓝 0, a i x ≠ 0 := by simp [T]
  let b := fun x : Vec d => ∏ i ∈ T, a i x
  have hb : AnalyticAt ℂ b 0 := Finset.analyticAt_fun_prod _ fun i _ => ha i
  have hn : ∀ᶠ x in generic 0, b x ≠ 0 := by
    have ht (i : T) := generic_ne (ha i.val) ((he i.val).mp i.property)
    filter_upwards [eventually_all.mpr ht] with x hx
    exact Finset.prod_ne_zero_iff.mpr fun i hi => hx ⟨i,hi⟩
  obtain ⟨C,hC⟩ := h F hF b hb (hn.frequently.filter_mono generic_le_nhds)
  have hc (i) (hi : ∃ᶠ x in 𝓝 0, a i x ≠ 0) : Normal (a i ∘ C.g) :=
    Normal.of_prod T (fun j _ => (ha j).comp_of_eq C.analytic C.center) hC ((he i).mpr hi)
  refine ⟨C,fun i => ?_,hc⟩
  by_cases hi : ∃ᶠ x in 𝓝 0, a i x ≠ 0
  · exact .inr (hc i hi)
  push Not at hi
  exact .inl (C.lim.eventually hi)

theorem minimal_exp {ι : Type} [Finite ι] [Nonempty ι] (a : ι → Ex d)
    (h : ∀ i j, a i ≤ a j ∨ a j ≤ a i) : ∃ i, ∀ j, a i ≤ a j := by
  classical
  letI := Fintype.ofFinite ι
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ (fun i => ∑ j, a i j) Finset.univ_nonempty
  refine ⟨i,fun j => ?_⟩
  rcases h i j with h|h
  · exact h
  intro k
  by_contra! he
  exact (not_lt_of_ge (hi j (Finset.mem_univ _)))
    (Finset.sum_lt_sum (fun t _ => h t) ⟨k,Finset.mem_univ _,he⟩)

end
end ZilberPink.ComplexGerms.Resolution
