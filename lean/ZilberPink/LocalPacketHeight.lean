import ZilberPink.LocalPacketProduct
import ZilberPink.LineApproxConjugates

/-!
# Degree times absolute height relative to a coefficient field

All the roots contribute the same absolute height.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section
open scoped NumberField

variable {E F K : Type} [Field E] [NumberField E] [Field F] [NumberField F] [Field K] [NumberField K]

abbrev embed (f : Polynomial (𝓞 E)) := f.map (algebraMap (𝓞 E) E)

theorem height_eq {f : Polynomial E} (hf : Irreducible f) (σ : E →+* K) (τ : E →+* F)
    {x : K} {y : F} (hx : (f.map σ).eval x = 0) (hy : (f.map τ).eval y = 0) :
    absoluteHeight x = absoluteHeight y := by
  letI : Fact (Irreducible f) := ⟨hf⟩
  letI := Module.Finite.of_basis (AdjoinRoot.powerBasisAux hf.ne_zero)
  letI : NumberField (AdjoinRoot f) := NumberField.of_module_finite E _
  rw [eval_map] at hx hy
  have h := absoluteHeight_map (AdjoinRoot.lift σ x hx) (AdjoinRoot.root f)
  have h' := absoluteHeight_map (AdjoinRoot.lift τ y hy) (AdjoinRoot.root f)
  rw [AdjoinRoot.lift_root] at h h'
  exact h.trans h'.symm

variable {f : Polynomial (𝓞 E)} (hf : f.Monic) (hi : Irreducible (embed f))
    {A : ℝ} (ha : Measures f A) {y : F} (τ : E →+* F) (hy : ((embed f).map τ).eval y = 0)
include hf hi ha hy

private theorem height_of_splits (σ : E →+* K) (hs : ((embed f).map σ).Splits) :
    f.natDegree * absoluteHeight y ≤ Real.log A := by
  classical
  let p := (embed f).map σ
  have hm : p.Monic := (hf.map _).map σ
  have hp : p.Separable := hi.separable.map
  let s : Finset K := ⟨p.roots,nodup_roots hp⟩
  have hc : s.card = f.natDegree := hs.natDegree_eq_card_roots.symm.trans
    (((hf.map _).natDegree_map σ).trans (hf.natDegree_map _))
  have he : f.map (coeffMap σ) = ∏ x ∈ s, (X-C x) := by
    rw [coeffMap,← Polynomial.map_map]
    exact hs.eq_prod_roots_of_monic hm
  have h := Real.log_le_log (Finset.prod_pos fun x _ => Height.mulHeight₁_pos x) (height_product hf σ he ha)
  rw [Real.log_prod (fun x _ => (Height.mulHeight₁_pos x).ne'),Real.log_pow] at h
  have hv : (0:ℝ) < Module.finrank ℚ K := Nat.cast_pos.mpr Module.finrank_pos
  have hh (x : K) (hx : x ∈ s) : Real.log (Height.mulHeight₁ x) = absoluteHeight y * Module.finrank ℚ K := by
    have ht := height_eq hi σ τ ((mem_roots hm.ne_zero).mp hx) hy
    exact (div_eq_iff hv.ne').mp ht
  rw [Finset.sum_congr rfl hh,Finset.sum_const,nsmul_eq_mul,hc] at h
  exact (mul_le_mul_iff_left₀ hv).mp (by linarith only [h])

theorem absoluteHeight_le : f.natDegree * absoluteHeight y ≤ Real.log A := by
  let K := (embed f).SplittingField
  letI : NumberField K := NumberField.of_module_finite E K
  exact height_of_splits hf hi ha τ hy (algebraMap E K) (SplittingField.splits _)

end
end ZilberPink.Precision.LineApprox.LocalPacket
