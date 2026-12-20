import ZilberPink.TubePathRectangle

/-!
# A common neighborhood for a path and its short extensions
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open Arcs Path.Homotopic.Quotient AffineLine
variable {A : Type} {χ : (D.X x).G → A} {χ' : (D.X y).G → A}

open unitInterval
variable {z : punctured (D.X x).P} {w : punctured (D.X y).P}
    (θ : Path (D.X x).w z) (β : Path (D.inclusion x z) (D.inclusion y w))

theorem near_avoids {K : Set ℂ} (hc : IsClosed K) (hk : K ⊆ punctured (D.X x).P) :
    ∀ᶠ t in 𝓝 x, K ⊆ punctured (D.X t).P := by
  let C := D.chart x
  have hu (i : Fin q) : D.sites x i ∉ K := by
    intro hi
    apply hk hi
    rw [← D.cover]
    exact mem_range_self i
  have ht := (C.continuous _ C.mem).tendsto
  rw [D.center] at ht
  have hh : ∀ᶠ t in 𝓝 x, ∀ i, D.branch x t i ∉ K := eventually_all.mpr fun i =>
    ((continuous_apply i).continuousAt.tendsto.comp ht).eventually (hc.isOpen_compl.mem_nhds (hu i))
  filter_upwards [C.opened.mem_nhds C.mem,hh] with t hy hv p hp he
  rw [← C.cover _ hy] at he
  obtain ⟨i,rfl⟩ := he
  exact hv i hp

theorem near_rectangle {U : Set B} (hu : U ∈ 𝓝 x) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ O ∈ 𝓝 (D.inclusion x z), ∀ a ∈ O, D.projection a ∈ U ∧
      a.val.2 ∈ Metric.closedBall z.val ρ ∧ (∀ t, (θ t).val ∈ punctured (D.X (D.projection a)).P) ∧
      (∀ b ∈ O, b.val.2 ∈ punctured (D.X (D.projection a)).P) := by
  obtain ⟨R,hR,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((isOpen_punctured _).mem_nhds z.property)
  let K := Metric.closedBall z.val (min R ρ) ∪ range (fun t => (θ t).val)
  have hh : K ⊆ punctured (D.X x).P := union_subset
    ((Metric.closedBall_subset_closedBall (min_le_left _ _)).trans hs) (by rintro _ ⟨t,rfl⟩;exact (θ t).property)
  have hc : IsClosed K := Metric.isClosed_closedBall.union (isCompact_range (continuous_subtype_val.comp θ.continuous)).isClosed
  have hn : ∀ᶠ a in 𝓝 (D.inclusion x z), D.projection a ∈ U ∧ K ⊆ punctured (D.X (D.projection a)).P :=
    (D.projection.continuous.tendsto (D.inclusion x z)).eventually (inter_mem hu (D.near_avoids (x := x) hc hh))
  have he : ∀ᶠ a in 𝓝 (D.inclusion x z), a.val.2 ∈ Metric.closedBall z.val (min R ρ) :=
    (continuous_snd.comp continuous_subtype_val).continuousAt.eventually
      (Metric.closedBall_mem_nhds _ (lt_min hR hρ))
  exact ⟨_,hn.and he,fun a ha => ⟨ha.1.1,Metric.closedBall_subset_closedBall (min_le_right _ _) ha.2,
    fun t => ha.1.2 (.inr ⟨t,rfl⟩),fun b hb => ha.1.2 (.inl hb.2)⟩⟩

end Family
end
end ZilberPink.Energy.Characters
