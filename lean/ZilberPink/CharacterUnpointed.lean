import ZilberPink.CharacterFreeMark
import ZilberPink.CharacterBranches

/-!
# Pointing an unordered holomorphic family
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

variable {B : Type*} [TopologicalSpace B] {U : Set ℂ}

/-- A family of unordered configurations with local analytic labels. -/
def Configuration (π : B → U) (q : ℕ) (S : B → Finset ℂ) : Prop :=
  ∀ x : B, ∃ f : Fin q → ℂ → ℂ, (∀ i, AnalyticAt ℂ (f i) (π x)) ∧
    ∀ᶠ y in 𝓝 x, Injective (fun i => f i (π y)) ∧ range (fun i => f i (π y)) = S y

variable {π : B → U} {q : ℕ} {S : B → Finset ℂ} (h : Configuration π q S) (hc : Continuous π)

namespace Configuration

def branch (x y : B) (i : Fin q) : ℂ := (h x).choose i (π y)

theorem local_labels (x : B) : ∀ᶠ y in 𝓝 x, Injective (h.branch x y) ∧ range (h.branch x y) = S y :=
  (h x).choose_spec.2

include hc in
theorem continuous_labels (x : B) : ∀ᶠ y in 𝓝 x, ContinuousAt (h.branch x) y := by
  have hp := continuous_subtype_val.comp hc
  have hv (i : Fin q) := (hp.tendsto x).eventually ((h x).choose_spec.1 i).eventually_analyticAt
  filter_upwards [eventually_all.mpr hv] with y hy
  exact continuousAt_pi.mpr fun i => (hy i).continuousAt.comp hp.continuousAt

include hc h in
theorem continuous_mark : Continuous (fun y => (FreeMark.plane (S y)).w.val) := by
  apply Complex.continuous_ofReal.comp
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have ht : ContinuousAt (fun y => 1+∑ i, ‖h.branch x y i‖) x := continuousAt_const.add
    (tendsto_finsetSum _ (fun i _ => (continuousAt_pi.mp ((h.continuous_labels hc x).self_of_nhds) i).norm))
  exact ht.congr_of_eventuallyEq ((h.local_labels x).mono fun y hy => FreeMark.radius_eq hy.1 hy.2)

def family : Family B q where
  X x := FreeMark.plane (S x)
  basepoint := h.continuous_mark hc
  sites x := ⟨h.branch x x,(h.local_labels x).self_of_nhds.1⟩
  cover x := (h.local_labels x).self_of_nhds.2
  branch := h.branch
  center _ := rfl
  local_branch x := ((h.continuous_labels hc x).and (h.local_labels x)).mono fun _ a => ⟨a.1,a.2.2⟩

def holomorphic (hq : 0 < q) : (h.family hc).Branches π :=
  ⟨hq,fun x => (h x).choose,fun x => (h x).choose_spec.1,fun _ => .of_forall fun _ _ => rfl⟩

end Configuration

end
end ZilberPink.Energy.Characters
