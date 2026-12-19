import ZilberPink.MidpointComplete

/-!
# A metric ultralimit of sequences with bounded distance from a fixed base
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section


structure MetricFamily (I : Type) where
  X : I → Type
  [metric : ∀ i, PseudoMetricSpace (X i)]
  base : ∀ i, X i
  l : Ultrafilter I

attribute [instance] MetricFamily.metric

namespace MetricFamily
variable {I : Type} (S : MetricFamily I)

def Point := {x : ∀ i, S.X i // ∃ C : ℝ, ∀ᶠ i in (S.l : Filter I), dist (x i) (S.base i) ≤ C}

def origin : S.Point := ⟨S.base,0,Eventually.of_forall fun _ => (dist_self _).le⟩

variable (x y z : S.Point)

theorem dist_exists : ∃ r, Tendsto (fun i => dist (x.val i) (y.val i)) S.l (𝓝 r) := by
  obtain ⟨a,ha⟩ := x.property
  obtain ⟨b,hb⟩ := y.property
  let f (i : I) := dist (x.val i) (y.val i)
  have he : ∀ᶠ i in (S.l : Filter I), f i ∈ Icc 0 (a+b) := by
    filter_upwards [ha,hb] with i hi hi'
    refine ⟨dist_nonneg,(dist_triangle _ (S.base i) _).trans ?_⟩
    rw [dist_comm (S.base i)]
    exact add_le_add hi hi'
  obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds (S.l.map f) (le_principal_iff.mpr he)
  exact ⟨c,hc⟩

instance : PseudoMetricSpace S.Point where
  dist x y := (S.dist_exists x y).choose
  dist_self x := tendsto_nhds_unique (S.dist_exists x x).choose_spec (by simp)
  dist_comm x y := tendsto_nhds_unique (S.dist_exists x y).choose_spec
    ((S.dist_exists y x).choose_spec.congr' (.of_forall fun _ => dist_comm _ _))
  dist_triangle x y z := le_of_tendsto_of_tendsto' (S.dist_exists x z).choose_spec
    ((S.dist_exists x y).choose_spec.add (S.dist_exists y z).choose_spec) (fun _ => dist_triangle _ _ _)

theorem limit : Tendsto (fun i => dist (x.val i) (y.val i)) S.l (𝓝 (dist x y)) :=
  (S.dist_exists x y).choose_spec

end MetricFamily

end
end ZilberPink.Transport
