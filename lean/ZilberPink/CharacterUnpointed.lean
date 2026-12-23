import ZilberPink.CharacterFamily
import ZilberPink.YPTrace
import ZilberPink.CharacterBranches

/-!
# Pointing an unordered holomorphic family
-/

/-!
## An ordinary point chosen continuously from the unmarked configuration
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover
namespace FreeMark

def radius (S : Finset ℂ) : ℝ := 1 + ∑ z ∈ S, ‖z‖

theorem radius_one (S : Finset ℂ) : 1 ≤ radius S :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem gap (S : Finset ℂ) {z : ℂ} (hz : z ∈ S) :
    1 ≤ dist (radius S : ℂ) z := by
  have hh := norm_sub_norm_le (radius S : ℂ) z
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (radius_one S)),← dist_eq_norm] at hh
  have h := Finset.single_le_sum (s := S) (fun x _ => norm_nonneg x) hz
  exact le_trans (by unfold radius; linarith only [h]) hh

def plane (S : Finset ℂ) : Plane :=
  ⟨S,⟨(radius S : ℂ),by
    intro h
    have ht := gap S h
    rw [dist_self] at ht
    exact not_le_of_gt zero_lt_one ht⟩⟩

theorem radius_eq {q : ℕ} {S : Finset ℂ} {p : Fin q → ℂ} (hi : Injective p) (hr : range p = S) :
    radius S = 1 + ∑ i, ‖p i‖ := by
  classical
  have he : S = Finset.univ.image p := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image,Finset.coe_univ,image_univ] using hr.symm
  rw [radius,he,Finset.sum_image hi.injOn]

theorem scale {S : Finset ℂ} (hn : S.Nonempty) {L A : ℝ} (hL : 0 ≤ L)
    (hA : L+S.card ≤ A) (hs : ∀ z ∈ S, ‖z‖ ≤ Real.exp L)
    (hg : ∀ z ∈ S, ∀ y ∈ S, z ≠ y → Real.exp (-L) ≤ dist z y) :
    Cut.PuncturedLine (plane S).cover S (PathCover.point (plane S).w) A := by
  have h : L ≤ A := (le_add_of_nonneg_right (by positivity)).trans hA
  have ht : 0 ≤ A := hL.trans h
  have hv := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  apply punctured_line S _ hn ht
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hz
    · change ‖(radius S : ℂ)‖ ≤ _
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (radius_one S))]
      refine le_trans ?_ (Real.exp_le_exp.mpr hA)
      have hh := Finset.sum_le_sum (s := S) hs
      simp only [Finset.sum_const,nsmul_eq_mul] at hh
      rw [radius,Real.exp_add]
      linarith only [hh,Real.one_le_exp_iff.mpr hL,
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp (S.card:ℝ)) (Real.exp_pos L).le]
    exact (hs z hz).trans (Real.exp_le_exp.mpr h)
  intro z hz y hy he
  rcases Finset.mem_insert.mp hz with rfl|hz <;> rcases Finset.mem_insert.mp hy with rfl|hy
  · exact (he rfl).elim
  · exact hv.trans (gap S hy)
  · rw [dist_comm]; exact hv.trans (gap S hz)
  exact (Real.exp_le_exp.mpr (neg_le_neg h)).trans (hg z hz y hy he)

end FreeMark

end
end ZilberPink.Energy.Characters

/-! ## The pointed family -/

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
