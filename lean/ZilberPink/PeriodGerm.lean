import Mathlib.Topology.LocallyConstant.Basic
import ZilberPink.GenericPeriodRank
import ZilberPink.LocalPeriodBound

/-!
# Generic period rank on a locally parametrized subvariety

The rank of a holomorphic flag differential takes its maximum
on a dense open set of parameters. This makes each germ of a
period bound locally constant. Classical preconnectedness then
identifies the maximum on every local parametrization with the
period dimension defined using all plots of the subvariety.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {Y : Subvariety X} {i x : X} {B : Vec d → Mat r}

/-- One integer tests every period bound near the center. The translating
parameters where the flag rank equals this integer form a dense open set. -/
theorem exists_periodBoundGerm_test (A : M.LocalPlot (Y : Set X) x d) (hi : x ∈ V.patch i)
    (hb : HorizontalFrame V.label (V.H i ∘ A.g) B) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ k : ℤ,
      (∀ t ∈ Metric.ball (0 : Vec d) ε, (flagRank V.label (fun s => B (t + s)) : ℤ) ≤ k) ∧
      IsOpen {t : Metric.ball (0 : Vec d) ε | (flagRank V.label (fun s => B (t.val + s)) : ℤ) = k} ∧
      Dense {t : Metric.ball (0 : Vec d) ε | (flagRank V.label (fun s => B (t.val + s)) : ℤ) = k} ∧
      M.Near x (fun y => y ∈ (Y : Set X) → ∀ q : ℤ, V.PeriodBoundGerm Y q y ↔ k ≤ q) := by
  let R := fun t : Vec d => flagRank V.label (fun s => B (t + s))
  have ha : ∀ᶠ t in 𝓝 (0 : Vec d), ∀ j l, AnalyticAt ℂ (fun s => B s j l) t :=
    eventually_all.mpr fun j => eventually_all.mpr fun l => (hb.analytic j l).eventually_analyticAt
  obtain ⟨ε, he, h⟩ := Metric.mem_nhds_iff.mp
    ((V.eventually_marked_local_plot A hi hb).and (A.lands.and (hb.flags.and ha)))
  let U := Metric.ball (0 : Vec d) ε
  have ho : IsOpen U := Metric.isOpen_ball
  have hc : IsConnected U := Metric.isConnected_ball he
  have han (j l) : AnalyticOnNhd ℂ (fun t => B t j l) U := fun _ ht => (h ht).2.2.2 j l
  have hdet (t) (ht : t ∈ U) : (B t).det ≠ 0 := (h ht).2.2.1.1
  obtain ⟨u, _, hu⟩ := exists_max_flagRank_on_dense (a := V.label)
    ho hc.isPreconnected hc.nonempty han hdet dense_univ
  let k : ℤ := R u
  have hk (t) (ht : t ∈ U) : (R t : ℤ) ≤ k := Int.ofNat_le.mpr (hu t ht)
  have hD : IsOpen {t : U | R u ≤ R t} ∧ Dense {t : U | R u ≤ R t} :=
    isOpen_dense_flagRank ho hc.isPreconnected han hdet ⟨u, u.property, le_rfl⟩
  have heq : {t : U | R u ≤ R t} = {t : U | (R t : ℤ) = k} := by
    ext t
    exact ⟨fun ht => le_antisymm (hk t t.property) (Int.ofNat_le.mpr ht),
      fun ht => Int.ofNat_le.mp ht.ge⟩
  rw [heq] at hD
  refine ⟨ε, he, k, hk, hD.1, hD.2, ?_⟩
  have hg : V.PeriodBoundGerm Y k x :=
    (V.periodBoundGerm_iff_local_rank A hi hb).mpr
      (mem_of_superset (Metric.ball_mem_nhds (0 : Vec d) he) hk)
  have hn : ∀ᶠ t in 𝓝 (0 : Vec d), V.PeriodBoundGerm Y k (A.g t) :=
    A.plot.eventually_of_near (A.center.symm ▸ ProjectiveModel.Near.near hg)
  apply A.near_on_of_eventually (A.center ▸ A.lands.self_of_nhds)
  filter_upwards [Metric.ball_mem_nhds (0 : Vec d) he, hn] with t ht hmax q
  constructor
  · intro hq
    let P := fun z => z ∈ (Y : Set X) → V.PeriodBoundAt Y q z
    have hp : ∀ᶠ v in 𝓝 (0 : Vec d), P (A.g (t + v)) :=
      (h ht).1.1.eventually_of_near (P := P) (by simpa only [add_zero] using hq)
    have hs : Tendsto (fun s : Vec d => s - t) (𝓝 t) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const : Continuous (fun s : Vec d => s - t)).tendsto t
    have hl : ∀ᶠ s in 𝓝 t, P (A.g s) := by
      simpa only [add_sub_cancel] using hs.eventually hp
    have hrel : ∀ᶠ s : U in 𝓝 (⟨t, ht⟩ : U), P (A.g s) :=
      (continuous_subtype_val.tendsto (⟨t, ht⟩ : U)).eventually hl
    obtain ⟨v, hv, hq'⟩ := ((mem_closure_iff_frequently.mp (hD.2 ⟨t, ht⟩)).and_eventually hrel).exists
    obtain ⟨⟨hf, hY, hi', hb'⟩, hy, _⟩ := h v.property
    rw [← hv]
    exact hq' hy d (fun s => A.g (v.val + s)) i _ (by simp only [add_zero]) hf hY hi' hb'
  · intro hle
    exact ProjectiveModel.Near.mono hmax fun _ hy hyY s f j C h₀ hf hl hj hC =>
      (hy hyY s f j C h₀ hf hl hj hC).trans hle

theorem near_periodBoundGerm_iff (A : M.LocalPlot (Y : Set X) x d) (k : ℤ) :
    M.Near x (fun y => y ∈ (Y : Set X) → (V.PeriodBoundGerm Y k y ↔ V.PeriodBoundGerm Y k x)) := by
  have hi := V.covers x
  obtain ⟨B, hb⟩ := V.transversality x d A.g A.plot
    (A.plot.eventually_of_near (A.center.symm ▸ V.openPatch x x hi))
  obtain ⟨_, _, _, _, _, _, hn⟩ := V.exists_periodBoundGerm_test A hi hb
  have hx := hn.self (A.center ▸ A.lands.self_of_nhds) k
  exact hn.mono fun _ h hy => (h hy k).trans hx.symm

variable [IrreducibleSpace X]
    (hc : IsPreconnected (M.value ⁻¹' (Y : Set X)))
    (hP : ∀ x ∈ (Y : Set X), ∃ d : ℕ, Nonempty (M.LocalPlot (Y : Set X) x d))

include hc hP in
/-- On a classically preconnected subvariety admitting local plots
everywhere, a bound on one germ is a bound for the period dimension. -/
theorem periodBoundGerm_iff_period_le (hx : x ∈ (Y : Set X)) (k : ℤ) :
    V.PeriodBoundGerm Y k x ↔ V.data.p Y ≤ k := by
  constructor
  · intro hg
    let S := M.value ⁻¹' (Y : Set X)
    letI : PreconnectedSpace S := Subtype.preconnectedSpace hc
    let P := fun z : S => V.PeriodBoundGerm Y k (M.value z)
    have hl : IsLocallyConstant P := by
      refine (IsLocallyConstant.iff_eventually_eq _).mpr fun z => ?_
      obtain ⟨d, ⟨A⟩⟩ := hP (M.value z) z.property
      have ht : ∀ᶠ w in 𝓝 z.val, M.value w ∈ (Y : Set X) →
          (V.PeriodBoundGerm Y k (M.value w) ↔ V.PeriodBoundGerm Y k (M.value z)) :=
        (M.eventually_point_iff (M.value z) _).mpr (V.near_periodBoundGerm_iff A k)
      filter_upwards [(continuous_subtype_val.tendsto z).eventually ht] with w hw
      exact propext (hw w.property)
    have hall (y : X) (hy : y ∈ (Y : Set X)) : V.PeriodBoundAt Y k y := by
      have hlocal : P ⟨M.point y, hy⟩ := by
        rw [hl.apply_eq_of_preconnectedSpace ⟨M.point y, hy⟩ ⟨M.point x, hx⟩]
        exact hg
      exact ProjectiveModel.Near.self hlocal hy
    classical
    obtain ⟨i, f, B, hf, hz, hb, hk⟩ :=
      Nat.findGreatest_spec (Nat.zero_le (r * r)) (V.periodTest_zero Y.isIrreducible.1)
    have h := hall (f 0) hz.self_of_nhds.2 _ f i B rfl hf
      (hz.mono fun _ h => h.2) hz.self_of_nhds.1 hb
    rwa [flagRank_eq_dim hb.flags.self_of_nhds.1 hk] at h
  · intro hk
    apply M.near_of_forall
    intro y _ s f j C h₀ hf hy hj hC
    exact (V.flagRank_le_period hf hy (h₀.symm ▸ hj) hC).trans hk

include hc hP in
theorem period_le_iff_local_rank (A : M.LocalPlot (Y : Set X) x d) (hi : x ∈ V.patch i)
    (hb : HorizontalFrame V.label (V.H i ∘ A.g) B) (k : ℤ) :
    V.data.p Y ≤ k ↔ ∀ᶠ t in 𝓝 (0 : Vec d), (flagRank V.label (fun s => B (t + s)) : ℤ) ≤ k :=
  (V.periodBoundGerm_iff_period_le hc hP (A.center ▸ A.lands.self_of_nhds) k).symm.trans
    (V.periodBoundGerm_iff_local_rank A hi hb)

theorem exists_ball_rank_of_germ
    (h : ∀ p : ℤ, V.PeriodBoundGerm Y p x ↔ V.data.p Y ≤ p)
    (A : M.LocalPlot (Y : Set X) x d) (hi : x ∈ V.patch i)
    (hb : HorizontalFrame V.label (V.H i ∘ A.g) B) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ t ∈ Metric.ball (0 : Vec d) ε, (flagRank V.label (fun s => B (t + s)) : ℤ) ≤ V.data.p Y) ∧
      IsOpen {t : Metric.ball (0 : Vec d) ε |
        (flagRank V.label (fun s => B (t.val + s)) : ℤ) = V.data.p Y} ∧
      Dense {t : Metric.ball (0 : Vec d) ε |
        (flagRank V.label (fun s => B (t.val + s)) : ℤ) = V.data.p Y} := by
  obtain ⟨ε, he, k, hle, ho, hd, hn⟩ := V.exists_periodBoundGerm_test A hi hb
  have hx : x ∈ (Y : Set X) := A.center ▸ A.lands.self_of_nhds
  have hk (q : ℤ) : V.data.p Y ≤ q ↔ k ≤ q :=
    (h q).symm.trans (hn.self hx q)
  rw [le_antisymm ((hk k).mpr le_rfl) ((hk _).mp le_rfl)]
  exact ⟨ε, he, hle, ho, hd⟩

include hc hP in
/-- The period dimension is the maximal flag rank on any sufficiently
small local parametrization, attained on a dense open set. -/
theorem exists_ball_period_rank (A : M.LocalPlot (Y : Set X) x d) (hi : x ∈ V.patch i)
    (hb : HorizontalFrame V.label (V.H i ∘ A.g) B) :
    ∃ ε : ℝ, 0 < ε ∧
      (∀ t ∈ Metric.ball (0 : Vec d) ε, (flagRank V.label (fun s => B (t + s)) : ℤ) ≤ V.data.p Y) ∧
      IsOpen {t : Metric.ball (0 : Vec d) ε |
        (flagRank V.label (fun s => B (t.val + s)) : ℤ) = V.data.p Y} ∧
      Dense {t : Metric.ball (0 : Vec d) ε |
        (flagRank V.label (fun s => B (t.val + s)) : ℤ) = V.data.p Y} :=
  V.exists_ball_rank_of_germ
    (V.periodBoundGerm_iff_period_le hc hP (A.center ▸ A.lands.self_of_nhds)) A hi hb

include hc hP in
/-- Every neighborhood of the origin contains a parameter realizing
the period dimension. The origin itself can have smaller rank. -/
theorem frequently_period_rank (A : M.LocalPlot (Y : Set X) x d) (hi : x ∈ V.patch i)
    (hb : HorizontalFrame V.label (V.H i ∘ A.g) B) :
    ∃ᶠ t in 𝓝 (0 : Vec d), (flagRank V.label (fun s => B (t + s)) : ℤ) = V.data.p Y := by
  obtain ⟨ε, he, _, _, hd⟩ := V.exists_ball_period_rank hc hP A hi hb
  let u : Metric.ball (0 : Vec d) ε := ⟨0, Metric.mem_ball_self he⟩
  exact (continuous_subtype_val.tendsto u).frequently (mem_closure_iff_frequently.mp (hd u))

end ZilberPink.Coordinates.Variation
