import ZilberPink.ComplexPoints
import ZilberPink.ShiftFrame

/-!
# Period bounds near a local parametrization

At nearby points the parameters read from the affine chart give
new centers for the local plot. Factoring any plot through this
parametrization makes its translated flag rank a test for a bound
on all plots, including those using other markings.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {S : Set X} {x : X}

/-- Read off a parameter with any prescribed germ property and
translate the local plot to center it at the corresponding point. -/
theorem ProjectiveModel.LocalPlot.near_recenter (A : M.LocalPlot S x d)
    {P : Vec d → Prop} (h : ∀ᶠ t in 𝓝 (0 : Vec d), P t) :
    M.Near x (fun y => y ∈ S →
      let t := A.q (M.chart A.j y)
      P t ∧ A.g t = y ∧ ∃ L : M.LocalPlot S y d, L.g = fun s => A.g (t + s)) := by
  have hx : x ∈ S := A.center ▸ A.lands.self_of_nhds
  have hq : Tendsto A.q (𝓝 (M.chart A.j x)) (𝓝 0) := by
    simpa only [A.origin] using A.analytic.continuousAt.tendsto
  have hr := A.recovers.near
  have hj := (A.recovers.self hx).1
  obtain ⟨U, hU, he⟩ := hr.in_chart hj
  have hp := hq.eventually (h.and (A.plot.eventually_plot.and A.lands.eventually_nhds))
  refine ⟨A.j, hj, _, inter_mem hU (A.analytic.eventually_analyticAt.and hp), ?_⟩
  intro y hy hu hyS
  let t := A.q (M.chart A.j y)
  have hrec := he y hy hu.1
  have hty : A.g t = y := (hrec.self hyS).2
  have ht : Tendsto (fun s : Vec d => t + s) (𝓝 0) (𝓝 t) := by
    simpa using (continuous_const.add continuous_id :
      Continuous (fun s : Vec d => t + s)).tendsto 0
  let L : M.LocalPlot S y d :=
    { j := A.j
      g := fun s => A.g (t + s)
      q := fun w => A.q w - t
      plot := hu.2.2.2.1
      center := by simpa only [add_zero] using hty
      lands := ht.eventually hu.2.2.2.2
      analytic := hu.2.1.fun_sub analyticAt_const
      origin := sub_self t
      recovers := by simpa only [add_sub_cancel] using hrec }
  exact ⟨hu.2.2.1, hty, L, rfl⟩

namespace Variation

variable (V : Variation M r)

/-- A rank bound for all plots of the subset centered at one point. -/
def PeriodBoundAt (Y : Subvariety X) (k : ℤ) (x : X) : Prop :=
  ∀ (s : ℕ) (f : Vec s → X) (i : X) (B : Vec s → Mat r),
    f 0 = x → M.Plot f → (∀ᶠ t in 𝓝 0, f t ∈ (Y : Set X)) → x ∈ V.patch i →
    HorizontalFrame V.label (V.H i ∘ f) B → (flagRank V.label B : ℤ) ≤ k

/-- A rank bound on the relative classical germ of the subvariety. -/
def PeriodBoundGerm (Y : Subvariety X) (k : ℤ) (x : X) : Prop :=
  M.Near x (fun y => y ∈ (Y : Set X) → V.PeriodBoundAt Y k y)

variable {Y : Subvariety X} {i : X} {B : Vec d → Mat r} {k : ℤ}
    (A : M.LocalPlot (Y : Set X) x d) (hi : x ∈ V.patch i)
    (hb : HorizontalFrame V.label (V.H i ∘ A.g) B)

include hi hb in
theorem periodBoundAt_iff_local_rank :
    V.PeriodBoundAt Y k x ↔ (flagRank V.label B : ℤ) ≤ k := by
  refine ⟨fun h => h d A.g i B A.center A.plot A.lands hi hb, ?_⟩
  intro h s f j C h₀ hf hy hj hC
  subst x
  exact (Int.ofNat_le.mpr (V.flagRank_le_local A hf hy hi hj hb hC)).trans h

include hi hb in
/-- Every sufficiently small translation is a marked plot of the
subvariety carrying the translated horizontal frame. -/
theorem eventually_marked_local_plot :
    ∀ᶠ t in 𝓝 (0 : Vec d),
      M.Plot (fun s => A.g (t + s)) ∧ (∀ᶠ s in 𝓝 (0 : Vec d), A.g (t + s) ∈ (Y : Set X)) ∧
      A.g t ∈ V.patch i ∧ HorizontalFrame V.label (fun s => V.H i (A.g (t + s)))
        (fun s => B (t + s)) := by
  have h₀ : A.g 0 ∈ V.patch i := A.center.symm ▸ hi
  filter_upwards [A.plot.eventually_plot, A.lands.eventually_nhds,
    A.plot.eventually_of_near (V.openPatch i _ h₀), V.eventually_horizontalFrame A.plot h₀ hb]
    with t hp hY hm hB
  have ht : Tendsto (fun s : Vec d => t + s) (𝓝 0) (𝓝 t) := by
    simpa using (continuous_const.add continuous_id :
      Continuous (fun s : Vec d => t + s)).tendsto 0
  exact ⟨hp, ht.eventually hY, hm, hB⟩

include hi hb in
/-- A bound on the translated flag ranks near zero is equivalent
to the same bound for all plots centered near the given point. -/
theorem periodBoundGerm_iff_local_rank :
    V.PeriodBoundGerm Y k x ↔ ∀ᶠ t in 𝓝 (0 : Vec d),
      (flagRank V.label (fun s => B (t + s)) : ℤ) ≤ k := by
  have hshift := V.eventually_marked_local_plot A hi hb
  constructor
  · intro h
    have hn : ∀ᶠ t in 𝓝 (0 : Vec d), A.g t ∈ (Y : Set X) → V.PeriodBoundAt Y k (A.g t) :=
      A.plot.eventually_of_near (A.center.symm ▸ h)
    filter_upwards [hn, A.lands, hshift] with t ht hy hs
    exact ht hy d (fun s => A.g (t + s)) i _ (by simp only [add_zero]) hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  · intro h
    refine (A.near_recenter (hshift.and h)).mono fun y hy hyY => ?_
    obtain ⟨⟨hs, hr⟩, he, L, hL⟩ := hy hyY
    have hm : y ∈ V.patch i := he ▸ hs.2.2.1
    have hB : HorizontalFrame V.label (V.H i ∘ L.g)
        (fun s => B (A.q (M.chart A.j y) + s)) := by
      rw [hL]
      exact hs.2.2.2
    exact (V.periodBoundAt_iff_local_rank L hm hB).mpr hr

end Variation
end ZilberPink.Coordinates
