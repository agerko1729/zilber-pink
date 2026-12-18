import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import ZilberPink.FiniteProjection
import ZilberPink.ImplicitRoot
import ZilberPink.MonicFamily

namespace ZilberPink.PrimeChart

open Coordinates Filter Set
open scoped Topology

variable {d : ℕ} (f : Polynomial (Pol d))

def rootGraph : Set (ℂ × Vec d) := {u | f.eval₂ (MvPolynomial.eval u.2) u.1 = 0}

def rootProj (u : rootGraph f) : Vec d := u.val.2

def simpleLocus : Set (Vec d) :=
  {t | ∀ w, f.eval₂ (MvPolynomial.eval t) w = 0 → f.derivative.eval₂ (MvPolynomial.eval t) w ≠ 0}

private theorem closed_rootGraph : IsClosed (rootGraph f) := by
  apply isClosed_eq _ continuous_const
  simp_rw [Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun j _ =>
    ((f.coeff j).continuous_eval.comp continuous_snd).mul (continuous_fst.pow j)

variable {f}

private theorem closed_rootProj (hm : f.Monic) : IsClosedMap (rootProj f) := by
  intro S hS
  have hc := (closed_rootGraph f).isClosedMap_subtype_val _ hS
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  obtain ⟨K, hK, hb⟩ := roots_bounded_near hm t
  have hn : ∀ᶠ v in 𝓝 t, ∀ w ∈ K, (w, v) ∉ Subtype.val '' S := by
    apply hK.eventually_forall_of_forall_eventually
    intro w _
    have hn : (w, t) ∉ Subtype.val '' S := by
      rintro ⟨u, hu, he⟩
      exact ht ⟨u, hu, congrArg Prod.snd he⟩
    exact (continuous_swap.tendsto (t, w)).eventually (hc.isOpen_compl.mem_nhds hn)
  filter_upwards [hn, hb] with v hv hb
  rintro ⟨u, hu, rfl⟩
  exact hv _ (hb _ u.property) ⟨u, hu, rfl⟩

private theorem finite_rootFiber (hm : f.Monic) (t : Vec d) : ((rootProj f) ⁻¹' {t}).Finite := by
  classical
  let L := (f.map (MvPolynomial.eval t)).roots.toFinset
  have h : ((rootProj f) ⁻¹' {t}) ⊆ Subtype.val ⁻¹' ((L : Set ℂ) ×ˢ {t}) := by
    intro u hu
    have he : u.val.2 = t := hu
    have hr : f.eval₂ (MvPolynomial.eval u.val.2) u.val.1 = 0 := u.property
    rw [he, Polynomial.eval₂_eq_eval_map] at hr
    exact ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hm.map _).ne_zero).mpr hr), he⟩
  exact ((L.finite_toSet.prod (finite_singleton t)).preimage Subtype.val_injective.injOn).subset h

private theorem root_chart (u : rootGraph f) (hs : rootProj f u ∈ simpleLocus f) :
    ∃ φ : OpenPartialHomeomorph (rootGraph f) (Vec d), u ∈ φ.source ∧ φ = rootProj f := by
  classical
  let t := u.val.2
  let z := u.val.1
  have hz : f.eval₂ (MvPolynomial.eval t) z = 0 := u.property
  obtain ⟨g, ha, hg, he⟩ := exists_analytic_root_of_coefficients MvPolynomial.eval f
    (fun j => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) (f.coeff j))
    hz (hs z hz)
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨W, hW, hoW, hzW⟩ := mem_nhds_iff.mp hU
  have hgood : ∀ᶠ v in 𝓝 t, v ∈ V ∧ g v ∈ W ∧ ContinuousAt g v := by
    filter_upwards [hV, ha.continuousAt.eventually (hoW.mem_nhds (hg.symm ▸ hzW)),
      ha.eventually_analyticAt] with v hv hw h
    exact ⟨hv, hw, h.continuousAt⟩
  obtain ⟨T, hT, hoT, ht⟩ := mem_nhds_iff.mp hgood
  have hiff (v) (hv : v ∈ T) (w) (hw : w ∈ W) : (w, v) ∈ rootGraph f ↔ w = g v :=
    hsub (show (w, v) ∈ U ×ˢ V from ⟨hW hw, (hT hv).1⟩)
  let s := fun v => if h : v ∈ T then (⟨(g v, v), (hiff v h _ (hT h).2.1).mpr rfl⟩ : rootGraph f) else u
  have heq (v) (hv : v ∈ T) : (s v).val = (g v, v) := by simp [s, hv]
  let φ : OpenPartialHomeomorph (rootGraph f) (Vec d) :=
    { toFun := rootProj f
      invFun := s
      source := Subtype.val ⁻¹' (W ×ˢ T)
      target := T
      map_source' := fun _ h => h.2
      map_target' := by
        intro v hv
        change (s v).val ∈ W ×ˢ T
        rw [heq v hv]
        exact ⟨(hT hv).2.1, hv⟩
      left_inv' := by
        intro x hx
        apply Subtype.ext
        rw [rootProj, heq _ hx.2, ← (hiff _ hx.2 _ hx.1).mp x.property]
      right_inv' := fun v hv => congrArg Prod.snd (heq v hv)
      open_source := (hoW.prod hoT).preimage continuous_subtype_val
      open_target := hoT
      continuousOn_toFun := (continuous_snd.comp continuous_subtype_val).continuousOn
      continuousOn_invFun := by
        intro v hv
        apply ContinuousAt.continuousWithinAt
        apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
        exact ((hT hv).2.2.prodMk continuousAt_id).congr_of_eventuallyEq
          ((hoT.eventually_mem hv).mono fun w hw => heq w hw) }
  exact ⟨φ, ⟨hzW, ht⟩, rfl⟩

theorem isCoveringMapOn_rootProj (hm : f.Monic) : IsCoveringMapOn (rootProj f) (simpleLocus f) :=
  (closed_rootProj hm).isCoveringMapOn_of_openPartialHomeomorph (fun t _ => finite_rootFiber hm t)
    (fun u hu => root_chart u hu)

/-- Continue a chosen simple root along a map from a simply connected,
locally path connected parameter space. -/
theorem exists_continuous_root {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A]
    [LocPathConnectedSpace A] {h : A → Vec d} {a : A} {z : ℂ} (hm : f.Monic)
    (hh : Continuous h) (hs : ∀ t, h t ∈ simpleLocus f) (hz : f.eval₂ (MvPolynomial.eval (h a)) z = 0) :
    ∃ g : A → ℂ, Continuous g ∧ g a = z ∧ ∀ t, f.eval₂ (MvPolynomial.eval (h t)) (g t) = 0 := by
  let u : rootGraph f := ⟨(z, h a), hz⟩
  obtain ⟨G, ⟨he, hG⟩, _⟩ := (isCoveringMapOn_rootProj hm).existsUnique_continuousMap_lifts
    ⟨h, hh⟩ (a₀ := a) (e₀ := u) rfl hs
  refine ⟨fun t => (G t).val.1, continuous_fst.comp (continuous_subtype_val.comp G.continuous),
    congrArg (fun v : rootGraph f => v.val.1) he, fun t => ?_⟩
  have heq : (G t).val.2 = h t := congrFun hG t
  rw [← heq]
  exact (G t).property

/-- The omitted endpoint need not have simple roots. -/
theorem exists_root_on_Ioc {h : ℝ → Vec d} {z : ℂ} (hm : f.Monic) (hh : ContinuousOn h (Ioc 0 1))
    (hs : ∀ t ∈ Ioc 0 1, ∀ w, f.eval₂ (MvPolynomial.eval (h t)) w = 0 →
      f.derivative.eval₂ (MvPolynomial.eval (h t)) w ≠ 0)
    (hz : f.eval₂ (MvPolynomial.eval (h 1)) z = 0) :
    ∃ g : ℝ → ℂ, ContinuousOn g (Ioc 0 1) ∧ g 1 = z ∧
      ∀ t ∈ Ioc 0 1, f.eval₂ (MvPolynomial.eval (h t)) (g t) = 0 := by
  let S := Ioc (0 : ℝ) 1
  have h₁ : (1 : ℝ) ∈ S := ⟨zero_lt_one, le_rfl⟩
  have hS : Convex ℝ S := convex_Ioc _ _
  have : ContractibleSpace S := hS.contractibleSpace ⟨1, h₁⟩
  have : LocPathConnectedSpace S := hS.locPathConnectedSpace
  obtain ⟨G, hc, he, hG⟩ := exists_continuous_root (a := (⟨1, h₁⟩ : S)) hm hh.restrict
    (fun t => hs t t.property) hz
  let g := fun t => if ht : t ∈ S then G ⟨t, ht⟩ else z
  have heq (t) (ht : t ∈ S) : g t = G ⟨t, ht⟩ := dif_pos ht
  refine ⟨g, continuousOn_iff_continuous_restrict.mpr ?_, (heq 1 h₁).trans he, fun t ht => ?_⟩
  · exact hc.congr fun t => (heq t t.property).symm
  · rw [heq t ht]
    exact hG ⟨t, ht⟩

end ZilberPink.PrimeChart
