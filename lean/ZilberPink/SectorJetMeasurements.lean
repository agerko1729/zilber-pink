import ZilberPink.SectorJetData
import ZilberPink.ABRSize

/-!
# From measured bands to a sector jet test

The germs may depend on the fixed degree and order.
Their group dimensions must agree with the component
dimension. The mean estimate needs common constants
before choosing the degree and order.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)


namespace SectorJetData

variable {V} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {Z : ℕ → Subvariety X}
    (E : V.SectorJetData I u g Z) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)


open Jets

def MeanBounds : Prop :=
  ∃ C : ℝ, ∀ l n : ℕ, 0 < l → 0 < n →
    ∀ᶠ a in (I : Filter ℕ), V.data.a (Z a) < V.data.a (E.B.Y a) → ∃ J : E.Germ a,
      finrank ℂ (lieSpace J.rational) = V.data.g (E.B.Y a) ∧ LinearBound C l n J.G J.φ

theorem tested_of_mean (h : E.MeanBounds) : E.Tested := by
  obtain ⟨C,h⟩ := h
  have h₀ := h 1 1 zero_lt_one zero_lt_one
  have hi (i : Fin (finrank ℂ (Mat r) + 1)) : ∀ᶠ a in (I : Filter ℕ),
      V.data.a (Z a) < V.data.a (E.B.Y a) → V.data.g (E.B.Y a) = i.val → ∃ J : E.Germ a, J.Tested := by
    rcases i.val.eq_zero_or_pos with hz | hp
    · filter_upwards [h₀] with a h hd hi
      obtain ⟨J,hj,_⟩ := h hd
      exact ⟨J,Or.inl ((hj.trans hi).trans hz)⟩
    obtain ⟨l,s,hl,hs,ht⟩ := exists_rank_test i.val C
    filter_upwards [h (i.val*l) s (Nat.mul_pos hp hl) hs] with a h hd hi
    obtain ⟨J,hj,h⟩ := h hd
    have hq := box_le_finrank_groupPolynomials J.rational l
    dsimp only at hq
    rw [hj,hi] at hq
    refine ⟨J,Or.inr ⟨i.val*l,s,hs,lt_of_not_ge fun hn => ?_⟩⟩
    rw [hj,hi] at hn
    have he := ht (i.val-1) _ _ hq (by rw [Nat.sub_add_cancel hp]; exact hn) h
    omega
  filter_upwards [h₀,eventually_all.mpr hi] with a h hi hd
  obtain ⟨J,hj,_⟩ := h hd
  exact hi ⟨_,Nat.lt_succ_of_le (lieSpace J.rational).finrank_le⟩ hd hj.symm

def Measured : Prop :=
  ∃ C η : ℝ, (Jets.radius V.label:ℝ) ≤ C ∧ 0 < η ∧ ∀ l n : ℕ, 0 < l → 0 < n →
    ∀ᶠ a in (I : Filter ℕ), V.data.a (Z a) < V.data.a (E.B.Y a) →
      ∃ (J : E.Germ a) (B : Mat r) (b : PolynomialBasis J.G l) (e : PolynomialGauge J.G l) (k : ℝ),
        finrank ℂ (lieSpace J.rational) = V.data.g (E.B.Y a) ∧ B.det ≠ 0 ∧ 1 < k ∧
        Submodule.span ℤ (Set.range b) = integralPolynomials J.G l ∧
        (∀ i, ‖e (monomialOn J.G l i)‖ ≤ k^(C*l)) ∧
        HasMeasuredBands J.G V.label B J.φ l n b e k C η

theorem tested_of_measured (h : E.Measured) : E.Tested := by
  obtain ⟨C,η,hC,hη,h⟩ := h
  apply E.tested_of_mean
  refine ⟨4*C/η,fun l n hl hn => ?_⟩
  filter_upwards [h l n hl hn] with a h hd
  obtain ⟨J,B,b,e,k,hj,hB,hk,hb,hm,h⟩ := h hd
  exact ⟨J,hj,h.linearBound hB hk hη hC hb hm⟩

end SectorJetData
end
end ZilberPink.Coordinates.Variation
