import ZilberPink.BBTIndexGrowth
import ZilberPink.RiemannModelPoints

/-!
# Specializing the product over the ordinary sheets at a branch value
-/

namespace ZilberPink.RiemannCover.LineProjection

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Coordinates Polynomial
variable {Ω : Type} [TopologicalSpace Ω] [T2Space Ω] (B : LineProjection Ω) {n : ℕ}

/-- If a test vanishes on the entire limiting fiber, every sheet tends to zero
in test value. No labeling of the individual limits of sheets is needed. -/
theorem limit_zero {f : Ω → ℂ} (hf : Continuous f) {t : ℂ} (h : ∀ x, B.j x = t → f x = 0)
    (u : ℕ → punctured B.P) (hu : Tendsto (Subtype.val ∘ u) atTop (𝓝 t)) (i : B.sheets.I) :
    Tendsto (fun k => f (B.sheets.list (u k) i).val) atTop (𝓝 0) := by
  intro V hV
  have he : ∀ᶠ s in 𝓝 t, ∀ x, B.j x = s → f x ∈ V :=
    B.over fun x hx => (hf.tendsto x).eventually (by rwa [h x hx])
  exact (hu.eventually he).mono fun k hk => hk _ (congrArg Subtype.val (B.sheets.list_proj (u k) i))

theorem specialize_product (v : Fin (n+1) → ℂ) {f : Ω → ℂ} (hf : Continuous f)
    (hz : ∀ x, B.j x = v 0 → f x = 0) (p r : PrimeChart.Pol (n+1))
    (hr : ∀ (y : Fin (n+1) → ℂ) (t : punctured B.P), y 0 = t.val →
      MvPolynomial.eval y r = ∏ i, (MvPolynomial.eval y p - f (B.sheets.list t i).val)) :
    MvPolynomial.eval v r = (MvPolynomial.eval v p) ^ Fintype.card B.sheets.I := by
  have hd : Dense (punctured B.P) := B.P.finite_toSet.countable.dense_compl ℂ
  obtain ⟨s,hs,ht⟩ := mem_closure_iff_seq_limit.mp (hd (v 0))
  let u (k : ℕ) : punctured B.P := ⟨s k,hs k⟩
  let y (k : ℕ) : Fin (n+1) → ℂ := Fin.cons (s k) (Fin.tail v)
  have hy : Tendsto y atTop (𝓝 v) := tendsto_pi_nhds.mpr (Fin.cases ht (fun _ => tendsto_const_nhds))
  have hp := (p.continuous_eval.tendsto v).comp hy
  have hh (i : B.sheets.I) : Tendsto (fun k => MvPolynomial.eval (y k) p - f (B.sheets.list (u k) i).val)
      atTop (𝓝 (MvPolynomial.eval v p)) := by
    simpa only [sub_zero,Function.comp_apply] using hp.sub (B.limit_zero hf hz u ht i)
  have he (k : ℕ) := hr (y k) (u k) rfl
  have hab := tendsto_finsetProd Finset.univ (fun i _ => hh i)
  simp only [← he,Finset.prod_const,Finset.card_univ] at hab
  exact tendsto_nhds_unique ((r.continuous_eval.tendsto v).comp hy) hab

end
end ZilberPink.RiemannCover.LineProjection
