import ZilberPink.AffineTarget
import ZilberPink.SPRegular

/-!
# Recovering a regular map into a chart from projective coordinate formulas
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

open ProjectiveModel MvPolynomial

theorem ProjectiveModel.regular_of_embedded_chart {k : ℕ} {a : T → Vec k}
    (h : N.RegularInCharts (Ambient.model (k+1)) (Ambient.embed ∘ a))
    {f : T → X} {j : Fin n} (u : Fin n → Fin k) (hj : ∀ y, M.rep (f y) j ≠ 0)
    (hc : ∀ y, M.chart j (f y) = a y ∘ u) : N.RegularInCharts M f := by
  intro x
  let A := Ambient.model (k+1)
  obtain ⟨U,i,b,P,D,hU,hx,hf⟩ := h x
  refine ⟨U,i,j,fun t => P (u t).succ * D 0,fun t => D (u t).succ * P 0,hU,hx,fun y hy => ?_⟩
  obtain ⟨hi,hb,hv⟩ := hf y hy
  let Y := Ambient.embed (a y)
  obtain ⟨h₀,he⟩ := Ambient.chart_embed (a y)
  change A.chart 0 Y = _ at he
  have hu (z) : A.chart b Y z = eval (N.chart i y) (P z) / eval (N.chart i y) (D z) := (hv z).2
  have ha : A.chart b Y 0 ≠ 0 := div_ne_zero h₀ hb
  have hp : eval (N.chart i y) (P 0) ≠ 0 := by
    intro H
    apply ha
    rw [hu,H,zero_div]
  refine ⟨hi,hj y,fun t => ?_⟩
  simp only [eval_mul]
  refine ⟨mul_ne_zero (hv _).1 hp,?_⟩
  calc
    _ = A.chart 0 Y (u t).succ := by rw [hc,he,Fin.cons_succ];rfl
    _ = A.chart b Y (u t).succ / A.chart b Y 0 := (div_div_div_cancel_right₀ hb _ _).symm
    _ = _ := by
      rw [hu,hu]
      have ha := (hv (u t).succ).1
      have hz := (hv 0).1
      field_simp

end
end ZilberPink.Coordinates
