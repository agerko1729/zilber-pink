import ZilberPink.BoundaryFamilyTransport
import ZilberPink.FirstMonodromyActual
import Mathlib.Topology.Separation.Lemmas

/-! On a common region, rational returns of an analytic family agree
with the central returns on a single neighborhood for all loops. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Metric Set Infinitesimal Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {D : Set ℂ} {x : D} {Γ : Subgroup (RationalChange r)}
    {A B : ℂ → Mat r} {L N : Mat r}

theorem generates_all : Generates (Set.univ : Set (Path x x)) := by
  apply top_unique
  intro g _
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  exact Submonoid.subset_closure ⟨γ,mem_univ _,hγ⟩

theorem Returns.matrix (h : Returns D A x.val L Γ) (ha : AnalyticOnNhd ℂ A D) (hl : L.det ≠ 0)
    (γ : Path x x) : ∃ e ∈ Γ, returnMatrix A γ L = e.l := by
  obtain ⟨e,he,ht⟩ := h _ (reach_move ha γ L)
  exact ⟨e,he,by rw [returnMatrix_eq_transport ha,ht,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hl)]⟩

theorem intertwines (ha : AnalyticOnNhd ℂ A D) (hb : AnalyticOnNhd ℂ B D)
    (hl : L.det ≠ 0) (hn : N.det ≠ 0) {γ : Path x x} (h : returnMatrix A γ L = returnMatrix B γ N) :
    returnMatrix B γ 1 * (N * L⁻¹) = (N * L⁻¹) * returnMatrix A γ 1 := by
  have hA := returnMatrix_mul (fun t => ha _ (γ t).property) 1 L hl
  have hB := returnMatrix_mul (fun t => hb _ (γ t).property) 1 N hn
  rw [one_mul] at hA hB
  rw [hA,hB] at h
  have hh := congrArg (fun X => N * X * L⁻¹) h.symm
  simpa only [mul_assoc,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hn),
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hl),mul_one] using hh

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {s : E} {M : E → Mat r} {C : E × ℂ → Mat r}

theorem constant_returns (hm : AnalyticAt ℂ M s) (hd : (M s).det ≠ 0)
    (ha : ∀ᶠ y in 𝓝 s, ∀ z ∈ D, AnalyticAt ℂ C (y,z))
    (hr : ∀ᶠ y in 𝓝 s, Returns D (fun z => C (y,z)) x.val (M y) Γ) :
    ∀ᶠ y in 𝓝 s, ∀ γ : Path x x, framedReturn C γ M y = framedReturn C γ M s := by
  obtain ⟨R,hR,h⟩ := Metric.mem_nhds_iff.mp
    (hm.eventually_analyticAt.and (((continuous_id.matrix_det.continuousAt.comp hm.continuousAt).eventually_ne hd).and (ha.and hr)))
  have hc : IsTotallyDisconnected (Set.range (RationalChange.l : RationalChange r → Mat r)) :=
    (Set.countable_range _).isTotallyDisconnected
  filter_upwards [ball_mem_nhds s hR] with y hy γ
  let f := framedReturn C γ M
  have hF : ContinuousOn f (ball s R) := by
    intro a ha
    obtain ⟨hm,hd,hC,_⟩ := h ha
    exact (analytic_framedReturn γ (fun t => hC _ (γ t).property) hm hd).continuousAt.continuousWithinAt
  have hsub : f '' ball s R ⊆ Set.range RationalChange.l := by
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨_,hd,hC,hΓ⟩ := h ha
    have hk : AnalyticOnNhd ℂ (fun z => C (a,z)) D := fun z hz =>
      (hC z hz).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    obtain ⟨e,_,he⟩ := hΓ.matrix hk hd γ
    exact ⟨e,he.symm⟩
  exact hc _ hsub ((convex_ball s R).isPreconnected.image f hF)
    (mem_image_of_mem f hy) (mem_image_of_mem f (mem_ball_self hR))

end
end ZilberPink.Fuchsian.BoundaryFamily
