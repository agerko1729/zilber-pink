import ZilberPink.ABHDisplace
import ZilberPink.ABHSamples

/-!
# Arithmetic comparison without containment of the source

With the separated base changed to a displaced singleton, the
output component need not contain the source. The rank estimate
still compares its defect with the defect of the original source.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor Set
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {A : Set X} {Z : Subvariety X}

local notation "ν" => n+r*r

theorem approximates_by_arithmetic (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hA : Chow.DefinedOverAlgebraics M.chow A) (hZ : (Z : Set X) ⊆ A) (hx : x ∈ (Z : Set X))
    (hu : Tendsto u (I : Filter ℕ) atTop) (hg : ((5*(2+(ν+r*r)) : ℕ) : ℝ) < g)
    (hl : ∀ y : ℕ → X, Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) → D.HasDisplacedLie I u g y) :
    ∃ t : ℕ → X, Tendsto (M.point ∘ t) (I : Filter ℕ) (𝓝 (M.point x)) ∧
      ∀ᶠ a in (I : Filter ℕ), ∃ Y : Subvariety X, t a ∈ (Y : Set X) ∧ (Y : Set X) ⊆ A ∧
        Chow.DefinedOverAlgebraics M.chow (Y : Set X) ∧ V.data.e Y ≤ V.data.e Z := by
  classical
  have hg' : 0 < g := (Nat.cast_nonneg _).trans_lt hg
  have hu' : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop := ⟨hg'.le,hu⟩
  let K := fun _ : ℕ => Z
  let k := (Order.height Z).toNat
  have hd : ∀ᶠ a in (I : Filter ℕ), (Order.height (K a)).toNat = k := .of_forall fun _ => rfl
  obtain ⟨y,W,Q,R,hy,hyZ,hs',hR,hker,hv⟩ := D.exists_flag_samples_of_mem (y₀ := fun _ => x) hs
    ⟨le_rfl,hu⟩ hg' hg.le tendsto_const_nhds (.of_forall fun _ => hx) hd
  have hh (C : ℕ) : ∀ᶠ a in (I : Filter ℕ), C * V.intrinsicHeight (K a) ≤ u a :=
    hu.eventually (eventually_ge_atTop (C * V.intrinsicHeight Z))
  obtain ⟨H,hH,hf⟩ := D.exists_marked_frames hs hy (hv.mono fun _ h => h.2.2) hh
  obtain ⟨t,ht,htA,hb,hl',hyt⟩ := (hl y hy).separated hu' hy hA (hyZ.mono fun _ h => hZ h)
  obtain ⟨e⟩ := D.exists_shiftedData hs hM hu' ht hb hker hl'
  obtain ⟨N⟩ := Locus.exists_maximalSystem hu e.coords
  have he := e.gap_coords hu'
  have hc (i) : Negligible I u g (fun a => D.flagGraph (y a) i - e.coords a i) := by
    simpa only [sub_add_sub_cancel] using (hyt i).add hu' (e.coords_close hu' ht i)
  let j := flagIndices n r
  have hj : M.rep x L.j ≠ 0 := by simpa only [L.center] using L.chart.self_of_nhds
  have hm (i) : Moderate I u g (fun a => M.chart L.j (t a) i) :=
    Sampling.moderate_of_limit hu' (tendsto_pi_nhds.mp ((M.continuousAt_chart hj).tendsto.comp ht) i)
  have hb' (i) : Negligible I u g (fun a => M.chart L.j (t a) i - e.coords a (j i)) := by
    apply (e.coords_close hu' ht (j i)).congr
    exact .of_forall fun a => congrArg (· - e.coords a (j i)) (congrFun (D.flagGraph_coords (t a)) i)
  have hland := FrameChart.eventually_landsOn j e.B hb hu' hM hm he hb' N e.chart e.chart_recovers
  let Y := fun a => if (e.chart a).LandsOn N.s (N.p a) (e.B.Y a) then e.B.Y a else whole X
  have hy' (a) : (e.chart a).LandsOn N.s (N.p a) (Y a) := by
    unfold Y
    split
    · assumption
    · exact .of_forall fun _ _ => mem_univ _
  have hsame : Y =ᶠ[(I : Filter ℕ)] e.B.Y := hland.mono fun _ ha => if_pos ha
  have hlie : ∀ᶠ a in (I : Filter ℕ), (e.chart a).AffineLifts N.s (N.p a) (Y a) := by
    filter_upwards [hsame,e.chart_lifts N hu] with a ha hl
    rwa [ha]
  obtain ⟨q⟩ := V.precisionInput_of_affine (P := fun _ => flagProjection n r) (Q := fun _ => Q)
    hu hd hs' hc he (fun _ _ => moderate_const hu' _) (fun _ _ => moderate_const hu' _)
    (hv.mono fun _ h => h.2.1) hR (hv.mono fun _ h => h.1) N e.chart hy' hlie (e.chart_rows N hu)
    hH (hf.mono fun _ h => h.1) (hf.mono fun _ h => h.2.1) (flagVariables n r)
    (hf.mono fun _ h => h.2.2) (e.chart_formula N hu' hM ht hb he)
  refine ⟨t,ht,?_⟩
  filter_upwards [q.comparison hu',hsame,e.B.contains,e.B.inside_of_defined hb hu hA htA,
    (e.B.small hb hu hM).2] with a hq he hc hA' ha
  rw [he] at hq
  obtain ⟨q⟩ := hq
  refine ⟨e.B.Y a,hc (mem_singleton _),hA',ha,?_⟩
  have hr := ComparisonGerm.rank V q (M.height_lt_top (whole X))
  change V.data.a (e.B.Y a) + sdim Z ≤ sdim (e.B.Y a) + V.data.a Z at hr
  change V.data.a (e.B.Y a) - sdim (e.B.Y a) ≤ V.data.a Z - sdim Z
  omega

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
