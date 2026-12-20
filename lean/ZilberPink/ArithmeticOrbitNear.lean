import ZilberPink.ArithmeticOrbitChart

/-!
# Local constancy under nearby coefficient conjugates forces an algebraic value
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Metric Module
namespace LowerDimension
variable {k n d : ℕ} {A : Set (Vec k)} {U : Set (Vec n)} {F : Vec n → Vec k}

theorem closed_on_specializations {x : Vec n} {U : Set (Vec n)} (hf : IsClosed U)
    (h : ∀ᶠ y in 𝓝 x, (∃ σ : ArithmeticAut, σ ∘ x = y) → y ∈ U) :
    ∀ᶠ y in 𝓝 x, Specialization.Specializes x y → y ∈ U := by
  obtain ⟨k,⟨C⟩⟩ := Specialization.exists_chart x
  have ht : Tendsto C.g (𝓝 0) (𝓝 x) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  obtain ⟨r,hr,hg⟩ := Metric.mem_nhds_iff.mp (C.analytic.eventually_analyticAt.and (C.lands.and (ht.eventually h)))
  let A := ball (0 : Vec k) r
  have he := small_off_orbit C isOpen_ball (isConnected_ball hr).isPreconnected (mem_ball_self hr)
    (fun _ hy => (hg hy).1) (fun _ hy => (hg hy).2.1)
  have hh (t : Vec k) (ht : t ∈ A) : C.g t ∈ U := by
    by_contra hn
    have hW : ∀ᶠ u in 𝓝 t, u ∈ A ∧ C.g u ∉ U :=
      inter_mem (isOpen_ball.mem_nhds ht) ((hg ht).1.continuousAt.eventually (hf.isOpen_compl.mem_nhds hn))
    obtain ⟨u,⟨hu,hn⟩,he⟩ := mem_closure_iff_nhds.mp (he.dense_complement t) _ hW
    exact he ⟨hu,fun hs => hn ((hg hu).2.2 hs)⟩
  let g := fun y : Vec n => y ∘ C.idx - x ∘ C.idx
  have ha : Continuous g := (continuous_pi fun i => continuous_apply (C.idx i)).sub continuous_const
  have hm : g x ∈ A := by simp [g,A,hr]
  filter_upwards [C.recover,ha.continuousAt.eventually (isOpen_ball.mem_nhds hm)] with y hy hy' hs
  rw [← hy hs]
  exact hh _ hy'

theorem algebraic_of_local_fixed {x : Vec n} {i : Fin n}
    (h : ∀ᶠ y in 𝓝 x, (∃ σ : ArithmeticAut, σ ∘ x = y) → y i = x i) : IsAlgebraic ℚ (x i) := by
  have he := closed_on_specializations (isClosed_eq (continuous_apply i) continuous_const) h
  obtain ⟨y,hy,ha,hs⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense x) _ he
  rw [← show y i = x i from hy hs]
  exact ha i

end LowerDimension
end
end ZilberPink.Coordinates
