import ZilberPink.GaugeRigidityGrade
import ZilberPink.PlaneVariationBracket
import ZilberPink.RationalPowerFixed
import ZilberPink.MetricCompact

/-!
# Monodromy on the filtration-preserving ideal

Every orbit on this complex ideal is bounded. The integral
points in it vanish, since a bounded integral orbit is
finite and the moving representation has no finite orbits
away from the origin.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Matrix Set
open scoped ComplexOrder
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z)

def invisible : Submodule ℂ (Vec D.s) :=
  D.flatIdeal.toSubmodule.comap (D.movingLieEquiv ℂ).toLinearMap

theorem invisible_eq_bot_iff : D.invisible = ⊥ ↔ D.flatIdeal = ⊥ := by
  constructor
  · intro h
    apply bot_unique
    intro v hv
    obtain ⟨x,rfl⟩ := (D.movingLieEquiv ℂ).surjective v
    have hx : x ∈ D.invisible := hv
    rw [h] at hx
    rw [show x = 0 from hx,map_zero]
    exact LieSubmodule.zero_mem _
  intro h
  apply bot_unique
  intro x hx
  change D.movingLieEquiv ℂ x ∈ D.flatIdeal at hx
  rw [h,LieSubmodule.mem_bot] at hx
  exact (D.movingLieEquiv ℂ).injective (hx.trans (map_zero _).symm)

theorem monodromy_invisible {e : RationalChange D.s} (he : e ∈ D.moving.variation.monodromyGroup z)
    {x : Vec D.s} (hx : x ∈ D.invisible) : e.l.mulVec x ∈ D.invisible := by
  obtain ⟨γ,rfl⟩ := he
  let E := D.moving.variation.transportChange γ
  have hm : D.E.adjointMap ℂ (E.l.mulVec x) = E.act (D.E.adjointMap ℂ x) := by
    have hh := D.flat_bracket γ x
    change D.E.adjointMap ℂ (E.l.mulVec x) * E.l = E.l * D.E.adjointMap ℂ x at hh
    change _ = E.l * D.E.adjointMap ℂ x * E.v
    rw [← hh,mul_assoc,E.lv,mul_one]
  apply (D.mem_flatIdeal_iff _).mpr
  rw [hm]
  exact (D.moving.variation.flatFlagGerm_along hs γ _).mp ((D.mem_flatIdeal_iff x).mp hx)

theorem bounded_orbit_invisible {x : Vec D.s} (hx : x ∈ D.invisible) :
    ∃ B : ℝ, ∀ e ∈ D.moving.variation.monodromyGroup z, ‖e.l.mulVec x‖ ≤ B := by
  let W := D.moving.variation
  have hp : Polarized 0 W.label (W.Q z) (W.H z z) := W.polarized z z (W.covers z)
  obtain ⟨δ,hd,hh⟩ := MetricCompact.quadratic_lower_bound (weil_posDef hp)
  let c := (pairing (W.Q z) x (star x)).re
  refine ⟨max 1 (c/δ),fun e he => ?_⟩
  let y := e.l.mulVec x
  have hy := weil_piece hp (D.flatIdeal_piece_zero (D.monodromy_invisible he hx))
  simp only [mul_zero,sub_zero,zpow_zero,one_smul] at hy
  have hq : MetricCompact.quadratic (weilForm 0 W.label (W.Q z) (W.H z z)) y = c := by
    rw [MetricCompact.quadratic,weilForm,← mulVec_mulVec,hy,dotProduct_transpose_mulVec,← pairing_eq_dotProduct]
    obtain ⟨γ,rfl⟩ := he
    rw [show star y = (W.transportChange γ).l.mulVec (star x) from (W.transportChange γ).star_mulVec_l x]
    exact congrArg Complex.re (W.transportChange_isometry γ _ _)
  have hb : ‖y‖ ^ 2 ≤ c / δ := (le_div_iff₀ hd).mpr ((hh.self_of_nhds y).trans_eq hq)
  rcases le_total ‖y‖ 1 with h | h
  · exact h.trans (le_max_left _ _)
  have he' : ‖y‖ ≤ ‖y‖ ^ 2 := by
    simpa only [mul_one,pow_two] using mul_le_mul_of_nonneg_left h (norm_nonneg y)
  exact (he'.trans hb).trans (le_max_right _ _)

theorem invisible_integral_eq_zero {x : Vec D.s} (hx : x ∈ D.invisible) (hi : Tensor.IntegralVec x) : x = 0 := by
  obtain ⟨B,hB⟩ := D.bounded_orbit_invisible hx
  apply D.noMonodromyInvariants.eq_zero
  refine (MetricCompact.finite_integral_norm_le B).subset ?_
  rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
  exact ⟨hi.mulVec (D.moving.variation.transportChange_integral γ).1,hB _ ⟨γ,rfl⟩⟩

theorem invisible_no_rational_subspace {S : Submodule ℂ (Vec D.s)}
    (hS : ∀ (σ : ℂ ≃+* ℂ) u, u ∈ S → σ ∘ u ∈ S) (hle : S ≤ D.invisible) : S = ⊥ := by
  apply bot_unique
  apply le_of_integralPoints_le hS
  intro v hv
  change complexEntries v = 0
  exact D.invisible_integral_eq_zero (hle hv) (fun i => ⟨v i,rfl⟩)

theorem flatIdeal_eq_bot_of_rational (hS : ∀ (σ : ℂ ≃+* ℂ) u, u ∈ D.invisible → σ ∘ u ∈ D.invisible) :
    D.flatIdeal = ⊥ :=
  D.invisible_eq_bot_iff.mp (D.invisible_no_rational_subspace hS le_rfl)

theorem flatIdeal_eq_bot_of_unbounded_orbits
    (h : ∀ v : Vec D.s, (∃ B : ℝ, ∀ e ∈ D.moving.variation.monodromyGroup z, ‖e.l.mulVec v‖ ≤ B) → v = 0) :
    D.flatIdeal = ⊥ :=
  D.invisible_eq_bot_iff.mp (bot_unique fun _ hx => h _ (D.bounded_orbit_invisible hx))

end
end ZilberPink.Coordinates.Variation.MonodromySplit
