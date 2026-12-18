import ZilberPink.ComplexPaths
import ZilberPink.IsometricTransport
import ZilberPink.LocalLattice
import ZilberPink.OrbitGerm

/-!
# The period image marked in a reference fiber

Transport the filtration along paths of the ambient base to one
reference point. This retains all monodromy translates. The
larger rational saturation is useful as an upper bound.
-/

namespace ZilberPink.Coordinates

open Filter Set Metric
open scoped Topology

variable {r d : ℕ}

namespace RationalChange

instance : Countable (RationalChange r) := by
  choose q hq using fun e : RationalChange r => e.l_rat
  apply Function.Injective.countable (f := q)
  intro e f he
  apply eq_of_left_eq
  ext i j
  rw [← hq, ← hq, he]

theorem det_left_ne_zero (e : RationalChange r) : e.l.det ≠ 0 := by
  have h : e.l.det * e.v.det = 1 := by rw [← Matrix.det_mul, e.lv, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one h

theorem comp_image (e f : RationalChange r) (S : Set (Vec r)) :
    (e.comp f).l.mulVec '' S = e.l.mulVec '' (f.l.mulVec '' S) := by
  rw [image_image]
  simp only [comp, Matrix.mulVec_mulVec]

end RationalChange

/-- Differential ranks of germs of holomorphic frames in a set.
The derivative is taken modulo the flag stabilizer. -/
def flagGermRanks (a : Fin r → ℤ) (S : Set (Mat r)) : Set ℤ :=
  {k | ∃ (d : ℕ) (F : Vec d → Mat r), (∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) ∧
    (∀ᶠ t in 𝓝 0, F t ∈ S) ∧ (flagRank a F : ℤ) = k}

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {Z : Subvariety X} {z i j x : X}

/-- Invertible frames of all filtrations transported to a fixed
fiber. Paths are allowed to leave the subvariety. -/
def periodImage (Z : Subvariety X) (z : X) : Set (Mat r) :=
  {B | B.det ≠ 0 ∧ ∃ x ∈ (Z : Set X), ∃ γ : Path (M.point x) (M.point z),
    ∀ p, step V.label B p = (V.transportChange γ).l.mulVec '' step V.label (V.H x x) p}

/-- Allow every rational change of marking. -/
def rationalImage (Z : Subvariety X) : Set (Mat r) :=
  {B | B.det ≠ 0 ∧ ∃ x ∈ (Z : Set X), ∃ e : RationalChange r,
    ∀ p, step V.label B p = e.l.mulVec '' step V.label (V.H x x) p}

theorem periodImage_subset : V.periodImage Z z ⊆ V.rationalImage Z := by
  rintro B ⟨hd, x, hx, γ, he⟩
  exact ⟨hd, x, hx, V.transportChange γ, he⟩

theorem transition_step (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) (p : ℤ) :
    (V.transition hi hj).l.mulVec '' step V.label (V.H j x) p = step V.label (V.H i x) p :=
  (V.transition hi hj).step_image (V.polarized j x hj).basis (V.polarized i x hi).basis
    (V.compatibility i j x hi hj) p

/-- One fixed change of basis transports the germ. For each
nearby parameter the corresponding path starts in the patch
and continues along the given path. -/
theorem plot_in_marked_fiber {g : Vec d → X} {B : Vec d → Mat r} (hg : M.Plot g)
    (hi : g 0 ∈ V.patch i) (hb : HorizontalFrame V.label (V.H i ∘ g) B)
    (η : Path (M.point (g 0)) (M.point z)) :
    ∃ e : RationalChange r, ∀ᶠ t in 𝓝 0, (e.l * B t).det ≠ 0 ∧
      ∃ γ : Path (M.point (g t)) (M.point z), ∀ p,
        step V.label (e.l * B t) p = (V.transportChange γ).l.mulVec '' step V.label (V.H (g t) (g t)) p := by
  let e := (V.transportChange η).comp (V.transition (V.covers _) hi)
  refine ⟨e, ?_⟩
  obtain ⟨ε, he, h⟩ := Metric.mem_nhds_iff.mp
    (hg.eventually_plot.and (hg.eventually_of_near (V.openPatch _ _ hi)))
  let U := ball (0 : Vec d) ε
  have h₀ : (0 : Vec d) ∈ U := mem_ball_self he
  have hc := (convex_ball (0 : Vec d) ε).isPathConnected ⟨0, h₀⟩
  have hf := ProjectiveModel.continuousOn_point_of_plots (M := M) (f := g) (U := U)
    (fun _ ht => (h ht).1)
  filter_upwards [ball_mem_nhds _ he, hb.flags] with t ht hB
  obtain ⟨γ, hγ⟩ := (hc.joinedIn t ht 0 h₀).map_continuousOn hf
  change Path (M.point (g t)) (M.point (g 0)) at γ
  have hmark : ∀ s, M.value (γ s) ∈ V.patch i := by
    intro s
    obtain ⟨v, hv, heq⟩ := hγ s
    have he' : g v = M.value (γ s) := congrArg M.value heq
    rw [← he']
    exact (h hv).2
  have ha : (e.l * B t).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero e.det_left_ne_zero hB.1
  refine ⟨ha, γ.trans η, fun p => ?_⟩
  have hq := V.transportChange_in γ hmark (h ht).2 hi
  change V.transportChange γ =
    (V.transition (V.covers (g 0)) hi).comp (V.transition (h ht).2 (V.covers (g t))) at hq
  rw [V.transportChange_trans γ η, hq, RationalChange.comp_image, RationalChange.comp_image,
    V.transition_step (h ht).2 (V.covers _) p, ← RationalChange.comp_image]
  exact (columnSpace_mul _ _ _).trans (congrArg (e.l.mulVec '' ·) (hB.2 p))

theorem plot_in_periodImage {g : Vec d → X} {B : Vec d → Mat r} (hg : M.Plot g)
    (hZ : ∀ᶠ t in 𝓝 0, g t ∈ (Z : Set X)) (hi : g 0 ∈ V.patch i)
    (hb : HorizontalFrame V.label (V.H i ∘ g) B) (η : Path (M.point (g 0)) (M.point z)) :
    ∃ e : RationalChange r, ∀ᶠ t in 𝓝 0, e.l * B t ∈ V.periodImage Z z := by
  obtain ⟨e, he⟩ := V.plot_in_marked_fiber hg hi hb η
  refine ⟨e, ?_⟩
  filter_upwards [hZ, he] with t ht h
  exact ⟨h.1, g t, ht, h.2⟩

theorem rank_mem_periodImage {g : Vec d → X} {B : Vec d → Mat r} (hg : M.Plot g)
    (hZ : ∀ᶠ t in 𝓝 0, g t ∈ (Z : Set X)) (hi : g 0 ∈ V.patch i)
    (hb : HorizontalFrame V.label (V.H i ∘ g) B) (η : Path (M.point (g 0)) (M.point z)) :
    (flagRank V.label B : ℤ) ∈ flagGermRanks V.label (V.periodImage Z z) := by
  obtain ⟨e, h⟩ := V.plot_in_periodImage hg hZ hi hb η
  let F := fun t => e.l * B t
  have ha : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0 :=
    analytic_mul_frame (A := fun _ => e.l) (fun _ _ => analyticAt_const) hb.analytic
  have he : flagKernel V.label B = flagKernel V.label F :=
    e.flagKernel_eq hb.analytic hb.flags.self_of_nhds.1 ha h.self_of_nhds.1
      (.of_forall fun t p => (columnSpace_mul _ _ _).symm)
  exact ⟨d, F, ha, h, congrArg (fun n : ℕ => (n : ℤ))
    (flagRank_eq_of_flagKernel_eq hb.flags.self_of_nhds.1 h.self_of_nhds.1 he).symm⟩

end Variation
end ZilberPink.Coordinates
