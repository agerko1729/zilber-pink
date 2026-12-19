import ZilberPink.ThermalExperiment
import ZilberPink.ThermalCloud
import ZilberPink.YYVolumeSelection

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

open MeasureTheory Transport.Replica

namespace Experiment
variable {I B : Type*} {s : I → Scale} {E : ∀ i, B → Experiment (s i)}
    (F : ∀ i, ℕ → ℕ → ∀ b, (E i b).Test)

/-- Exactly the same pair of readings evaluates every test and replica. -/
def trials (i : I) : Trials B where
  Ω b := (E i b).Sample
  measurableSpace _ := inferInstance
  μ b := (E i b).law
  prob _ := inferInstance
  error j n b := (F i j n b).error
  nonneg j n b := (F i j n b).nonneg
  measurable j n b := (F i j n b).measurable_error
  integrable j n b := (F i j n b).integrable_error

variable {l : Filter I} {u : Ultrafilter B}

/-- The budget slope is uniform in the replica. The absolute offsets
are allowed to depend on the scale and replica. -/
def Growth (l : Filter I) (u : Ultrafilter B) (copies : ℕ → ℝ) (cloud : B → ℝ) : Prop :=
  ∀ j, ∃ C ≥ (1:ℝ), ∀ᶠ i in l, ∀ n, ∃ A w c : ℝ, 0 ≤ w ∧ ∀ᶠ b in (u : Filter B),
    let t := s i
    let T := F i j n b
    ∃ D ≥ (0:ℝ), temperature (copies n) (cloud b)*D ≤ 2*t.eta*Real.sqrt t.r ∧
      T.S.tau = temperature (copies n) (cloud b) ∧ T.S.flags ≤ C ∧ T.S.logQ ≤ C ∧
      t.signal ≤ C*T.R ∧ T.S.logD ≤ copies n * cloud b * C*(t.m+t.r) + w*Real.log (D+1)+c ∧
      T.S.budget ≤ A+C*(1+t.h+t.m)*D

theorem smallMeans_of_growth {copies : ℕ → ℝ} {cloud : B → ℝ}
    (hn : ∀ n, 0 < copies n) (hb : Tendsto cloud (u : Filter B) atTop)
    (hc : Tendsto (fun i => (s i).cost) l (𝓝 0)) (h : Growth F l u copies cloud) :
    SmallMeans l u (trials F) := by
  apply smallMeans hc
  intro j
  obtain ⟨C,hC,he⟩ := h j
  refine ⟨C+1,he.mono fun i hi n => ?_⟩
  obtain ⟨A,w,c,hw,hy⟩ := hi n
  filter_upwards [hb.eventually ((s i).eventually_fits (hn n) hC A w c hw),hy] with b hfit hf
  obtain ⟨D,hD,hD',hτ,hf,hq,hr,hd,hu⟩ := hf
  exact ⟨(F i j n b).pair (hfit D hD hD' _ _ _ _ _ hτ hf hq hr hd hu)⟩

/-- Stabilize the finite embedding data, retain the almost-sure template
conditions, and approximate the common geometric targets simultaneously.
Each chosen sample lies in its two respective packets by construction. -/
theorem select_of_growth {copies : ℕ → ℝ} (hn : ∀ n, 0 < copies n)
    (cloud : B → ℕ) (hb : Tendsto cloud (u : Filter B) atTop) (k : I → ℕ) (hk : Tendsto k l atTop)
    (hc : Tendsto (fun i => (s i).cost) l (𝓝 0)) (h : Growth F l u copies (fun b => cloud b))
    (T : ∀ i, ℕ → ∀ b, Set (E i b).Sample) (hm : ∀ i j b, MeasurableSet (T i j b))
    (ht : ∀ i j, Tendsto (fun b => (E i b).law.real (T i j b)) (u : Filter B) (𝓝 1))
    {K : I → Type*} [∀ i, Finite (K i)] (place : ∀ i b, (E i b).Sample → K i) :
    ∃ (x : ∀ i b, (E i b).Sample) (e : ∀ i, K i) (q : I → ℕ → ℕ) (m : I → ℕ),
      Tendsto m l atTop ∧ (∀ i n, n ≤ q i n) ∧
      (∀ i, ∀ᶠ b in (u : Filter B), place i b (x i b) = e i) ∧
      (∀ i j, ∀ᶠ b in (u : Filter B), x i b ∈ T i j b) ∧
      (∀ i n, ∀ᶠ b in (u : Filter B), ∀ j < m i, (F i j (q i n) b).error (x i b) < 1 / ((m i : ℝ)+1)) :=
  (smallMeans_of_growth F hn (tendsto_natCast_atTop_atTop.comp hb) hc h).select k hk cloud hb T hm ht place

end Experiment
end
end ZilberPink.Thermal
