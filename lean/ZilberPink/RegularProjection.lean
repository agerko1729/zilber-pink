import ZilberPink.AffineClosure
import ZilberPink.AffinePiece

/-!
# Zariski openness of local injectivity of a projection

Two distinct points with equal image form an algebraically
locally closed condition on pairs. Local injectivity fails
precisely when the classical closure contains the diagonal
point. This closure is an affine polynomial zero set.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {n d : ℕ}

theorem AffineZeroSet.failure_of_injectivity {A : Set (Vec n)} (hA : AffineZeroSet A)
    (π : Vec n →L[ℂ] Vec d) :
    AffineZeroSet {x | ¬ ∃ U ∈ 𝓝 x, InjOn π (A ∩ U)} := by
  have hr : Module.finrank ℂ (Vec n × Vec n) = Module.finrank ℂ (Vec (n + n)) := by
    simp only [Module.finrank_prod, Vec, Module.finrank_pi, Fintype.card_fin]
  let e := (LinearEquiv.ofFinrankEq _ _ hr).toContinuousLinearEquiv
  let L := (LinearMap.fst ℂ (Vec n) (Vec n)).comp e.symm.toLinearEquiv.toLinearMap
  let R := (LinearMap.snd ℂ (Vec n) (Vec n)).comp e.symm.toLinearEquiv.toLinearMap
  let Δ : Vec n →ₗ[ℂ] Vec (n + n) :=
    e.toLinearEquiv.toLinearMap.comp (LinearMap.id.prod LinearMap.id)
  let S := (L ⁻¹' A ∩ R ⁻¹' A) ∩ (π.toLinearMap.comp (L - R)) ⁻¹' {0}
  let D := (L - R) ⁻¹' {0}
  have hS : AffineZeroSet S := ((hA.preimage L).inter (hA.preimage R)).inter
    (AffineZeroSet.origin.preimage _)
  have hD : AffineZeroSet D := AffineZeroSet.origin.preimage _
  have hpair (u v : Vec n) : e (u, v) ∈ S \ D ↔ u ∈ A ∧ v ∈ A ∧ π u = π v ∧ u ≠ v := by
    change (((e.symm (e (u, v))).1 ∈ A ∧ (e.symm (e (u, v))).2 ∈ A) ∧
      π ((e.symm (e (u, v))).1 - (e.symm (e (u, v))).2) = 0) ∧
      (e.symm (e (u, v))).1 - (e.symm (e (u, v))).2 ≠ 0 ↔ _
    simp only [e.symm_apply_apply, map_sub, sub_eq_zero, ne_eq, and_assoc]
  have he : {x | ¬ ∃ U ∈ 𝓝 x, InjOn π (A ∩ U)} = Δ ⁻¹' closure (S \ D) := by
    ext x
    change (¬ ∃ U ∈ 𝓝 x, InjOn π (A ∩ U)) ↔ e (x, x) ∈ closure (S \ D)
    constructor
    · intro hn
      by_contra hc
      have hh : e ⁻¹' (closure (S \ D))ᶜ ∈ 𝓝 (x, x) :=
        (isClosed_closure.isOpen_compl.preimage e.continuous).mem_nhds hc
      obtain ⟨U, hU, W, hW, hs⟩ := mem_nhds_prod_iff.mp hh
      refine hn ⟨U ∩ W, inter_mem hU hW, fun u hu v hv hp => ?_⟩
      by_contra hne
      exact hs (show (u, v) ∈ U ×ˢ W from ⟨hu.2.1, hv.2.2⟩)
        (subset_closure ((hpair u v).mpr ⟨hu.1, hv.1, hp, hne⟩))
    · rintro hc ⟨U, hU, hinj⟩
      have hh : ∀ᶠ z in 𝓝 (e (x, x)), e.symm z ∈ U ×ˢ U := by
        apply (e.symm.continuous.tendsto _).eventually
        rw [e.symm_apply_apply]
        exact prod_mem_nhds hU hU
      obtain ⟨z, hz, hu, hv⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually hh).exists
      obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective z
      rw [e.symm_apply_apply] at hu hv
      obtain ⟨hu', hv', hp, hne⟩ := (hpair u v).mp hz
      exact hne (hinj ⟨hu', hu⟩ ⟨hv', hv⟩ hp)
  rw [he]
  exact (hS.closure_diff hD).preimage Δ

namespace ProjectiveModel

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] (M : ProjectiveModel X n)

/-- Points where the chart is defined and the linear map is
injective on its classical germ. -/
def regularProjection (j : Fin n) (π : Vec n →L[ℂ] Vec d) : Set X :=
  {x | M.rep x j ≠ 0 ∧ ∃ U ∈ 𝓝 (M.chart j x), InjOn π (M.affinePiece j (whole X) ∩ U)}

/-- Local injectivity on the model is a Zariski open condition.
No differential or smoothness assumption is required. -/
theorem isOpen_regularProjection (j : Fin n) (π : Vec n →L[ℂ] Vec d) :
    IsOpen (M.regularProjection j π) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, U, hU, hI⟩
  have hj : ∃ x ∈ (whole X : Set X), M.rep x j ≠ 0 := ⟨x, mem_univ _, hx⟩
  let A := PrimeChart.locus (M.chartPrime j (whole X) hj)
  have hA := (AffineZeroSet.locus (M.chartPrime j (whole X) hj)).failure_of_injectivity π
  have hh : ∃ W ∈ 𝓝 (M.chart j x), InjOn π (A ∩ W) := by
    have hr := M.eventually_affinePiece j (whole X) hj hx
    refine ⟨_, inter_mem hU hr, hI.mono ?_⟩
    exact fun _ h => ⟨h.2.2 h.1, h.2.1⟩
  obtain ⟨p, hp, hz⟩ := hA (M.chart j x) (fun hn => hn hh)
  have hn : x ∉ {y | M.rep y j ≠ 0 → MvPolynomial.eval (M.chart j y) p = 0} := fun h => hp (h hx)
  filter_upwards [(M.isClosed_chart_equation j p).isOpen_compl.mem_nhds hn] with y hy
  have hyj : M.rep y j ≠ 0 := fun h => hy (fun h' => (h' h).elim)
  obtain ⟨W, hW, h⟩ : ∃ W ∈ 𝓝 (M.chart j y), InjOn π (A ∩ W) :=
    by_contra fun he => hy (fun _ => hz _ he)
  exact ⟨hyj, W, hW, h.mono (inter_subset_inter_left _ (M.affinePiece_subset j (whole X) hj))⟩

end ProjectiveModel
end ZilberPink.Coordinates
