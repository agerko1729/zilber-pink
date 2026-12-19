import ZilberPink.NAArc
import ZilberPink.FASection

/-!
# Holomorphic maximum tests on horizontal frames

A local maximum for the bounded power of the total energy
plus a harmonic perturbation forces all the specified
projections to be constant in a neighborhood.
-/

namespace ZilberPink.Coordinates.FixedPart.Pencil

open Filter Matrix Set Metric SplitAnalytic
open scoped Topology Matrix.Norms.Elementwise

variable {r d : ℕ} {w : ℤ} {a : Fin r → ℤ} {D : Pencil w a}
    {Q : Matrix (Fin r) (Fin r) ℚ} {v : Vec r} {H F : Vec d → Mat r} {b : Vec d → ℂ}

private theorem constant_of_rays {f : Vec d → Vec r} (hf : AnalyticAt ℂ f 0)
    (hc : ∀ u : Vec d, ∀ᶠ z : ℂ in 𝓝 0, f (z • u) = f 0) : ∀ᶠ u in 𝓝 0, f u = f 0 := by
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
  filter_upwards [ball_mem_nhds _ hε] with u hu
  let l := fun z : ℂ => z • u
  have he : AnalyticOnNhd ℂ (f ∘ l) (closedBall 0 1) := by
    intro z hz
    have h : l z ∈ ball 0 ε := by
      simp only [mem_ball, dist_zero_right, l, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg u) (by simpa using hz)).trans_lt (by simpa using hu)
    exact (hs h).comp (analyticAt_id.smul analyticAt_const)
  have h : (f ∘ l) 1 = f 0 := he.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_closedBall 0 1).isPreconnected (by simp) (hc u) (by simp)
  simpa only [Function.comp_apply, l, one_smul] using h

private theorem real_part_constant (hb : AnalyticAt ℂ b 0)
    (hm : IsLocalMax (fun t => (b t).re) 0) : ∀ᶠ t in 𝓝 0, (b t).re = (b 0).re := by
  have hh : IsLocalMax (norm ∘ Complex.exp ∘ b) 0 := by
    filter_upwards [hm] with t ht
    simp only [Function.comp_apply, Complex.norm_exp]
    exact Real.exp_le_exp.mpr ht
  have he := Complex.norm_eventually_eq_of_isLocalMax
    ((analyticAt_cexp.comp hb).eventually_analyticAt.mono fun _ h => h.differentiableAt) hh
  filter_upwards [he] with t ht
  simp only [Function.comp_apply, Complex.norm_exp] at ht
  exact Real.exp_injective ht

theorem total_eq_of_projections (D : Pencil w a) (Q : Matrix (Fin r) (Fin r) ℚ) {B C : Mat r}
    (he : ∀ p ∈ D.edges, (projector a B p).mulVec v = (projector a C p).mulVec v) :
    D.total Q B v = D.total Q C v := by
  unfold total
  exact Finset.sum_congr rfl fun p hp => by rw [he p hp]

theorem component_eq_of_projections (D : Pencil w a) {B C : Mat r}
    (he : ∀ p ∈ D.edges, (projector a B p).mulVec v = (projector a C p).mulVec v) (p : ℤ) :
    hodgeComponent a B v p = hodgeComponent a C v p := by
  by_cases hp : ∃ i, a i = p
  · obtain ⟨i, rfl⟩ := hp
    rw [component_eq, component_eq, he _ (D.covers i).1, he _ (D.covers i).2]
  push Not at hp
  simp only [hodgeComponent, if_neg (hp _)]
  exact (mulVec_zero _).trans (mulVec_zero _).symm

theorem Good.frame_stationary (hD : D.Good) (h : HorizontalFrame a H F) (h₀ : F 0 = H 0)
    (ht : ∀ᶠ t in 𝓝 0, HorizontalFrame a (fun u => H (t + u)) (fun u => F (t + u)))
    (hpol : ∀ᶠ t in 𝓝 0, Polarized w a Q (H t)) (hv : star v = v) (hn : v ≠ 0)
    (hb : AnalyticAt ℂ b 0)
    (hm : IsLocalMax (fun t => boundedPower D.e (D.total Q (H t) v) + (b t).re) 0) :
    ∀ᶠ t in 𝓝 0, (∀ p ∈ D.edges, (projector a (H t) p).mulVec v = (projector a (H 0) p).mulVec v) ∧
      (b t).re = (b 0).re := by
  choose f hf hf₀ hu hdf using fun p => exists_section h h₀ ht (projection_mem a (H 0) p v)
  have hF : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (h.analytic i)
  have hc (u : Vec d) : ∀ᶠ z : ℂ in 𝓝 0, ∀ p ∈ D.edges, f p (z • u) = f p 0 := by
    let l := fun z : ℂ => z • u
    have hl : AnalyticAt ℂ l 0 := analyticAt_id.smul analyticAt_const
    have hl₀ : l 0 = 0 := zero_smul _ _
    have ht' : Tendsto l (𝓝 0) (𝓝 0) := by simpa only [hl₀] using hl.continuousAt.tendsto
    have he : ∀ᶠ z in 𝓝 0, ∀ p ∈ D.edges, (f p ∘ l) z = (f p ∘ l) 0 := by
      refine hD.arc_stationary (H := H ∘ l) (f := fun p => f p ∘ l)
        (hF.comp_of_eq hl hl₀).continuousAt ?_ (ht'.eventually h.flags) (ht'.eventually hpol)
        hv hn (fun p _ => (hf p).comp_of_eq hl hl₀) ?_ ?_ (fun p _ => hdf p u) (hb.comp_of_eq hl hl₀) ?_
      · simpa only [Function.comp_apply, hl₀] using h₀
      · intro p _
        simpa only [Function.comp_apply, hl₀] using hf₀ p
      · intro p _
        simp only [Function.comp_apply, hl₀]
        exact ht'.eventually (hu p)
      filter_upwards [ht'.eventually hm] with z hz
      simpa only [Function.comp_apply, hl₀] using hz
    simpa only [Function.comp_apply, hl₀] using he
  have hconst : ∀ᶠ t in 𝓝 0, ∀ p ∈ D.edges, f p t = f p 0 :=
    (eventually_all_finset D.edges).mpr fun p hp =>
      constant_of_rays (hf p) fun u => (hc u).mono fun _ h => h p hp
  have he : ∀ᶠ t in 𝓝 0, ∀ p ∈ D.edges, (projector a (H t) p).mulVec v =
      (projector a (H 0) p).mulVec v := by
    filter_upwards [hpol, hconst, (eventually_all_finset D.edges).mpr (fun p _ => hu p)] with t hb hc hu p hp
    have hq := D.flip p hp
    have he := projection_complement hpol.self_of_nhds p v
    rw [hv, ← hf₀, ← hf₀, ← hc p hp, ← hc _ hq] at he
    rw [← hf₀, ← he, mulVec_add, projector_fixes a _ hb.basis _ (hu p hp).1,
      projector_kills a _ hb _ (hu _ hq).1, add_zero, hc _ hp]
  have hmax : IsLocalMax (fun t => (b t).re) 0 := by
    filter_upwards [he, hm] with t he hm
    change boundedPower D.e (D.total Q (H t) v) + (b t).re ≤ _ at hm
    rw [D.total_eq_of_projections Q he] at hm
    exact le_of_add_le_add_left hm
  exact he.and (real_part_constant hb hmax)

end ZilberPink.Coordinates.FixedPart.Pencil
