import ZilberPink.AnalyticDirections
import ZilberPink.GenericFilter

/-!
# A common projection direction for constructible germs

Off the origin, a constructible set with empty interior lies
locally in a proper holomorphic zero set. A countable cover by
balls suffices to choose one direction of finite order in all
the resulting local equations.
-/

namespace ZilberPink.Coordinates

open ComplexGerms Filter Metric Set
open scoped Topology

variable {d : ℕ} {S : Set (Vec (d + 1))}

/-- A single direction outside the closure works at every
nonzero center. The local equation may depend on the center. -/
theorem exists_direction_of_constructible (he : interior S = ∅)
    (h : ∀ x, x ≠ 0 → ConstructibleAt S x) :
    ∃ v : Vec (d + 1), v ≠ 0 ∧ v ∉ closure S ∧ ∀ x, x ≠ 0 →
      ∃ f : Vec (d + 1) → ℂ, AnalyticAt ℂ f x ∧ (∀ᶠ y in 𝓝 x, y ∈ S → f y = 0) ∧
        analyticOrderAt (fun z : ℂ => f (x + z • v)) 0 < ⊤ := by
  let A : Set (Vec (d + 1)) := {0}ᶜ
  have ha : IsOpen A := isClosed_singleton.isOpen_compl
  have hw : (A \ closure S).Nonempty := by
    have hu : (1 : Vec (d + 1)) ∈ A := one_ne_zero
    have hh := eventually_nhds_of_generic (P := fun y => y ∉ S) ((h 1 hu).generic_compl he)
    obtain ⟨v, hv, hv'⟩ := (hh.and (generic_le_nhds (ha.mem_nhds hu))).exists
    exact ⟨v, hv', fun hcl => (mem_closure_iff_frequently.mp hcl) hv⟩
  have hlocal (x : A) : ∃ (ε : ℝ) (f : Vec (d + 1) → ℂ), 0 < ε ∧
      AnalyticOnNhd ℂ f (ball x.val ε) ∧ (∃ t ∈ ball x.val ε, f t ≠ 0) ∧
      ∀ y ∈ ball x.val ε, y ∈ S → f y = 0 := by
    obtain ⟨f, hf, hn, hm⟩ := (h _ x.property).generic_compl he
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and hm)
    obtain ⟨y, hy, hy'⟩ := (hn.and_eventually (ball_mem_nhds _ hε)).exists
    exact ⟨ε, f, hε, fun _ ht => (hsub ht).1, ⟨y, hy', hy⟩,
      fun _ ht hs => by_contra fun hne => (hsub ht).2 hne hs⟩
  choose ε f hp hf hn hzero using hlocal
  let B (x : A) := ball x.val (ε x)
  obtain ⟨C, hc, hsub⟩ := (HereditarilyLindelofSpace.isLindelof A).elim_nhds_subcover'
    (fun x hx => B ⟨x, hx⟩) (fun x hx => ball_mem_nhds _ (hp ⟨x, hx⟩))
  let R (x : A) := {v : Vec (d + 1) | ∃ y ∈ B x, analyticOrderAt (fun z : ℂ => f x (y + z • v)) 0 = ⊤}
  have hR (x : A) : IsMeagre (R x) :=
    isMeagre_infinite_order_directions isOpen_ball (isConnected_ball (hp x)).isPreconnected (hf x) (hn x)
  have hm : IsMeagre (⋃ x ∈ C, R x) := isMeagre_biUnion hc (fun x _ => hR x)
  obtain ⟨v, hv, hv'⟩ := not_subset.mp (fun h' => not_isMeagre_of_isOpen (ha.sdiff isClosed_closure) hw (hm.mono h'))
  refine ⟨v, hv.1, hv.2, fun x hx => ?_⟩
  obtain ⟨u, hu, hx'⟩ := mem_iUnion₂.mp (hsub hx)
  refine ⟨f u, hf u x hx', ?_, lt_top_iff_ne_top.mpr fun hh => ?_⟩
  · filter_upwards [isOpen_ball.mem_nhds hx'] with y hy
    exact hzero u y hy
  · exact hv' (mem_iUnion₂.mpr ⟨u, hu, x, hx', hh⟩)

end ZilberPink.Coordinates
