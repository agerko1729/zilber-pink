import ZilberPink.ABFGerm
import ZilberPink.ABFSize
import ZilberPink.ABERankJets

/-!
# A single finite test for submersivity

Degree and order are chosen before the group and the
germ, using only dimension and the proposed constant.
The center may therefore be selected after the test.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Module MvPolynomial
open scoped Topology
noncomputable section

open scoped Matrix.Norms.Frobenius

def LinearBound {r k : ℕ} (C : ℝ) (l n : ℕ) (G : Set (Mat r)) (φ : Vec k → Mat r) : Prop :=
  (weight (pullback G l φ) n : ℝ) ≤ C * l * finrank ℂ (groupPolynomials G l)

theorem exists_jet_test (h : ℕ) (C : ℝ) :
    ∃ l n : ℕ, 0 < l ∧ 0 < n ∧ ∀ {r k : ℕ} {G : Set (Mat r)} (hG : RationalGroup G),
      finrank ℂ (lieSpace hG) = h → ∀ φ : Vec k → Mat r, (∀ᶠ w in 𝓝 0, φ w ∈ G) →
      AnalyticAt ℂ φ 0 →
      (∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ φ t).toLinearMap.range ≤ finrank ℂ (fderiv ℂ φ 0).toLinearMap.range) →
      LinearBound C l n G φ → h ≤ finrank ℂ (fderiv ℂ φ 0).toLinearMap.range := by
  rcases h.eq_zero_or_pos with rfl | hh
  · refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
    intros
    exact Nat.zero_le _
  obtain ⟨d,n,hd,hn,ht⟩ := exists_rank_test h C
  refine ⟨h*d,n,Nat.mul_pos hh hd,hn,?_⟩
  intro r k G hG hdim φ hφ ha hr hb
  have hq := box_le_finrank_groupPolynomials hG d
  dsimp only at hq
  rw [hdim] at hq
  apply ht _ _ _ hq _ hb
  apply weight_bound (pullback G (h*d) φ) ha hr (pullback_analytic hG hφ ha)
  intro p
  obtain ⟨f,_,he⟩ := pullback_germ hG hφ p
  exact ⟨fun T => eval (EndHodge.pack (T⁻¹ * φ 0)) f,he⟩

end
end ZilberPink.Coordinates.Jets
