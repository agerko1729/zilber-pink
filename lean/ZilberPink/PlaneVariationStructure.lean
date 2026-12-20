import ZilberPink.PlaneVariationOperations

/-! Rationality of the structure constants of a flat bilinear operation. -/

namespace ZilberPink.Coordinates.PlaneVariation.Global

open Filter Matrix HodgeMinors Fuchsian
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {f : ℂ → X} {V : Variation M d} {hf : Curve M P f}
    (F : Global V hf) (J : Operation d) (v : Vec d) (hJ : J.Flat V)

include hJ

private theorem power_bound_aux (q : Pole P) (b : ℂ → ℂ) (p : ℂ)
    (h : ∀ᶠ t in 𝓝[≠] p, b t ∈ q.region ∧ b t ∉ P ∧ q.u (b t) = t-p)
    (ha : MeromorphicAt (F.reverse (.inr q) ∘ b) p)
    (hc : MeromorphicAt (F.gauge (.inr q) ∘ b) p) :
    PowerBoundAt (F.transformed J v ∘ b) p := by
  let A := fun t => phase (V.endBasis hf q).G.D.L (logCoord ((t-p)/q.scale))
  let C := fun t => F.reverse (.inr q) (b t) * A t
  obtain ⟨he,hi⟩ := phase_scaled_at (V.endBasis hf q).G.D.L p q.scale_ne
  have h₁ : PowerBoundAt C p := (powerBoundAt_of_meromorphic ha).mul he
  have h₂ : PowerBoundAt (fun t => (C t)⁻¹) p := by
    apply (hi.mul (powerBoundAt_of_meromorphic hc)).congr
    filter_upwards [h] with t ht
    change (A t)⁻¹ * F.gauge (.inr q) (b t) = (F.reverse (.inr q) (b t) * A t)⁻¹
    rw [Matrix.mul_inv_rev,← F.gauge_inv (i := .inr q) ht.1,
      nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (F.gauge_det (i := .inr q) ht.1))]
  apply (J.bound_transform v h₁ h₂).congr
  filter_upwards [h] with t ht
  rw [Function.comp_apply,F.transformed_end J v hJ q ht.1 ht.2.1,Pole.param,ht.2.2]

theorem regular_transformed : Fuchsian.Regular P (F.transformed J v) := by
  refine regular_of_power_bounds (fun _ hz => F.analytic_transformed J v hJ hz) ?_ ?_
  · intro p hp
    let q : Pole P := some ⟨p,hp⟩
    have hz : p ∈ V.logChart P f (.inr q) := Pole.center hp
    apply power_bound_aux F J v hJ q id p _ (frobenius_analytic (F.reverse_analytic hz)).meromorphicAt
      (frobenius_analytic (F.gauge_analytic hz)).meromorphicAt
    filter_upwards [nhdsWithin_le_nhds (q.opened.mem_nhds hz),eventually_off P p] with t ht hn
    exact ⟨ht,hn,rfl⟩
  apply powerBoundInfinity_of_inv
  apply power_bound_aux F J v hJ none (fun z => z⁻¹) 0 _ (meromorphic_entries F.mero_inv)
    (meromorphic_entries F.mero)
  filter_upwards [Pole.near_back (none : Pole P)] with t ht
  exact ⟨ht.1,ht.2,by simp [Pole.u]⟩

end
end ZilberPink.Coordinates.PlaneVariation.Global
