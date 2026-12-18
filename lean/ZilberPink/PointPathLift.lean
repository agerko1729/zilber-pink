import Mathlib.Topology.LocallyConstant.Basic
import ZilberPink.ImplicitRoot
import ZilberPink.ProperProjection
import ZilberPink.RootCovering

namespace ZilberPink.PrimeChart

open Coordinates Filter Set
open scoped Topology

variable {n d : ℕ}

/-- A tuple of simple roots lies on a unique local analytic graph. -/
theorem exists_analytic_tuple {f : Fin n → Polynomial (Pol d)} {t : Vec d} {y : Vec n}
    (hr : ∀ i, (f i).eval₂ (MvPolynomial.eval t) (y i) = 0)
    (hs : ∀ i, (f i).derivative.eval₂ (MvPolynomial.eval t) (y i) ≠ 0) :
    ∃ g : Vec d → Vec n, AnalyticAt ℂ g t ∧ g t = y ∧
      ∃ U ∈ 𝓝 y, ∀ᶠ v in 𝓝 t, ∀ x ∈ U,
        (∀ i, (f i).eval₂ (MvPolynomial.eval v) (x i) = 0) ↔ x = g v := by
  choose g ha hg he using fun i => exists_analytic_root_of_coefficients MvPolynomial.eval (f i)
    (fun j => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) ((f i).coeff j))
    (hr i) (hs i)
  have H : ∀ᶠ w in 𝓝 (y, t), ∀ i, (f i).eval₂ (MvPolynomial.eval w.2) (w.1 i) = 0 ↔
      w.1 i = g i w.2 := by
    refine eventually_all.mpr fun i => ?_
    have hc : Continuous (fun w : Vec n × Vec d => (w.1 i, w.2)) :=
      ((continuous_apply i).comp continuous_fst).prodMk continuous_snd
    exact (hc.tendsto (y, t)).eventually (he i)
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp H
  refine ⟨fun v i => g i v, analyticAt_pi_iff.mpr ha, funext hg, U, hU, ?_⟩
  filter_upwards [hV] with v hv x hx
  have hh := hsub (show (x, v) ∈ U ×ˢ V from ⟨hx, hv⟩)
  exact ⟨fun h => funext fun i => (hh i).mp (h i), fun h i => (hh i).mpr (congrFun h i)⟩

variable (P : Spec n) [Algebra (Pol d) (Coord P)] [Algebra.IsIntegral (Pol d) (Coord P)]
  [IsScalarTower ℂ (Pol d) (Coord P)] [FaithfulSMul (Pol d) (Coord P)]

/-- On a connected parameter set, continuous simple coordinate roots
satisfy the joint equations everywhere if they do at one point. -/
theorem points_of_simple_roots {T : Type*} [TopologicalSpace T] {S : Set T}
    (hc : IsPreconnected S) {h : T → Vec d} {u : T → Vec n} (hh : ContinuousOn h S)
    (hu : ContinuousOn u S)
    (hr : ∀ s ∈ S, ∀ i, (minpoly (Pol d) (coords P i)).eval₂ (MvPolynomial.eval (h s)) (u s i) = 0)
    (hs : ∀ s ∈ S, ∀ i,
      (minpoly (Pol d) (coords P i)).derivative.eval₂ (MvPolynomial.eval (h s)) (u s i) ≠ 0)
    {s₀ : T} (hs₀ : s₀ ∈ S) (h₀ : ∃ g : Coord P →ₐ[ℂ] ℂ, Above g (h s₀) ∧ u s₀ = g ∘ coords P) :
    ∀ s ∈ S, ∃ g : Coord P →ₐ[ℂ] ℂ, Above g (h s) ∧ u s = g ∘ coords P := by
  have : PreconnectedSpace S := Subtype.preconnectedSpace hc
  let R := fun s : S => ∃ g : Coord P →ₐ[ℂ] ℂ, Above g (h s) ∧ u s = g ∘ coords P
  have hR : IsLocallyConstant R := by
    apply (IsLocallyConstant.iff_eventually_eq R).mpr
    intro s
    obtain ⟨β, _, hβ, U, hU, he⟩ := exists_analytic_tuple (hr s s.property) (hs s s.property)
    have ht : Tendsto (fun a : S => h a) (𝓝 s) (𝓝 (h s)) := hh.restrict.tendsto s
    have hv : Tendsto (fun a : S => u a) (𝓝 s) (𝓝 (u s)) := hu.restrict.tendsto s
    by_cases hy : R s
    · obtain ⟨g, hg, heq⟩ := hy
      have hgl := hg.near_lift (coords P) (heq ▸ hU)
      filter_upwards [ht.eventually he, hv.eventually hU, ht.eventually hgl] with a ha haU hl
      obtain ⟨k, hk, hkU⟩ := hl
      have h₁ := (ha _ haU).mp (hr a a.property)
      have h₂ := (ha _ hkU).mp (fun i => hk.root (coords P i))
      exact propext ⟨fun _ => ⟨g, hg, heq⟩, fun _ => ⟨k, hk, h₁.trans h₂.symm⟩⟩
    · obtain ⟨K, hK, hcl, hsub⟩ := exists_mem_nhds_isClosed_subset hU
      have hne (g : Coord P →ₐ[ℂ] ℂ) (hg : Above g (h s)) : g ∘ coords P ∈ Kᶜ := by
        intro hgK
        have heq := (he.self_of_nhds _ (hsub hgK)).mp (fun i => hg.root (coords P i))
        exact hy ⟨g, hg, (heq.trans hβ).symm⟩
      filter_upwards [hv.eventually hK, ht.eventually (upper_lift P hcl.isOpen_compl hne)]
        with a ha ha'
      refine propext ⟨?_, fun h => (hy h).elim⟩
      rintro ⟨k, hk, heq⟩
      exact (ha' k hk (heq ▸ ha)).elim
  intro s hs'
  exact (hR.apply_eq_of_preconnectedSpace ⟨s₀, hs₀⟩ ⟨s, hs'⟩).mp h₀

/-- A path in the simple locus lifts continuously on the half-open interval
through any given lift of the right endpoint. -/
theorem exists_point_on_Ioc {h : ℝ → Vec d} (hh : ContinuousOn h (Ioc 0 1))
    (hs : ∀ s ∈ Ioc 0 1, ∀ i z,
      (minpoly (Pol d) (coords P i)).eval₂ (MvPolynomial.eval (h s)) z = 0 →
      (minpoly (Pol d) (coords P i)).derivative.eval₂ (MvPolynomial.eval (h s)) z ≠ 0)
    {g : Coord P →ₐ[ℂ] ℂ} (hg : Above g (h 1)) :
    ∃ u : ℝ → Vec n, ContinuousOn u (Ioc 0 1) ∧ u 1 = g ∘ coords P ∧
      ∀ s ∈ Ioc 0 1, ∃ k : Coord P →ₐ[ℂ] ℂ, Above k (h s) ∧ u s = k ∘ coords P := by
  choose v hv he hr using fun i => exists_root_on_Ioc
    (minpoly.monic (Algebra.IsIntegral.isIntegral (R := Pol d) (coords P i)))
    hh (fun s ht => hs s ht i) (hg.root (coords P i))
  let u := fun s i => v i s
  have hu : ContinuousOn u (Ioc 0 1) := continuousOn_pi.mpr hv
  have hu₁ : u 1 = g ∘ coords P := funext he
  exact ⟨u, hu, hu₁, points_of_simple_roots P isPreconnected_Ioc hh hu (fun s ht i => hr i s ht)
    (fun s ht i => hs s ht i _ (hr i s ht)) ⟨zero_lt_one, le_rfl⟩ ⟨g, hg, hu₁⟩⟩

end ZilberPink.PrimeChart
