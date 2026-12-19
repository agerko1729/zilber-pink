import ZilberPink.MotionBumpGerm
import ZilberPink.ZVAtlas

/-!
# Local Lipschitz regularity of energy in a marked family
-/

namespace ZilberPink.Energy.Motion

open Function Set Filter
open scoped Topology
noncomputable section

open Cut Hermitian Metric MeasureTheory

variable {Y : Type*} [TopologicalSpace Y] {U : Set ℂ}
    {Ω : Type*} [TopologicalSpace Ω] {A : PlaneAtlas Ω} {e : Ω → ℝ}

/-- Marked local energy germs. The energy may have different
values on different sheets of the parameter atlas. -/
structure Markings (D : Punctures U Y) (q r : ℕ) (A : PlaneAtlas Ω) (e : Ω → ℝ) where
  npos : 0 < q
  F : Ω → Type
  [group : ∀ x, Group (F x)]
  space : Ω → ℂ → Type
  [top : ∀ x t, TopologicalSpace (space x t)]
  Z : ∀ x t, FlatCover (F x) (space x t)
  rep : ∀ x, F x →* Mat r
  energy : ∀ x, e ∘ (A.chart x).lift =ᶠ[𝓝 (A.proj x)] fun t => wholeEnergy (Z x t) (rep x)
  nonempty : ∀ x, (wholeValues (Z x (A.proj x)) (rep x)).Nonempty
  p : Ω → (Fin q ↪ ℂ)
  label : Ω → Fin q → Y
  center : ∀ x i, (D.proj (label x i)).val = A.proj x
  at_center : ∀ x i, D.site (label x i) = p x i
  base : ∀ x, (Z x (A.proj x)).base = (range (p x))ᶜ
  local_motion : ∀ x, ∀ᶠ t in 𝓝 (A.proj x),
    Nearby (Z x (A.proj x)) (Z x t) (p x) (fun i => D.branch (label x i) t)

variable {D : Punctures U Y} {q r : ℕ} (L : Markings D q r A e)

include L in
theorem Markings.regular (ho : IsOpen U) : A.Regular e := by
  letI := L.top
  letI := L.group
  refine PlaneAtlas.regular_of_local_motions L.energy L.nonempty fun x => ?_
  let p := L.p x
  obtain ⟨B⟩ := exists_motionBumps p.injective
  let f := fun t i => D.branch (L.label x i) t
  have he : f (A.proj x) = p := by
    funext i
    have hi := (D.germ (L.label x i)).eq_of_nhds
    rw [L.at_center,L.center] at hi
    exact hi.symm
  have hf : ContDiffAt ℝ 2 f (A.proj x) := by
    refine contDiffAt_pi.mpr fun i => ?_
    have h := D.analytic_branch ho (L.label x i)
    rw [L.center] at h
    exact h.contDiffAt.restrict_scalars ℝ
  refine ⟨fun t => B.motion (f t),B.disks,B.compact_disks,fun z _ => ?_,
    .of_forall fun t _ hz => B.outside _ hz,(congrArg B.motion he).trans B.at_center,
    nearby_bumps B he hf.continuousAt (L.base x) (L.local_motion x)⟩
  have hh := ContDiffAt.comp (f := Prod.fst) (A.proj x,z) hf contDiffAt_fst
  exact B.smooth.contDiffAt.comp (A.proj x,z) (hh.prodMk contDiffAt_snd)

end
end ZilberPink.Energy.Motion
