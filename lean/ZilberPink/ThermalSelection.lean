import ZilberPink.ThermalExperiment
import ZilberPink.ThermalCloud
import ZilberPink.YYVolumeSelection

/-!
# Selecting replicas from countably many observations

Push the original law forward to the range of the errors and
event indicators. This space of real sequences fits the replica
selection theorem even when the original samples are functions
on all finite formats. Each sequence has a representative. The
finite place label is read from that representative, so neither
the label nor the choice of representative needs to be measurable.
-/

namespace ZilberPink.Transport.Replica
open Filter MeasureTheory Topology
noncomputable section

variable {I B : Type*} {l : Filter I} {u : Ultrafilter B}
    {Ω : I → B → Type*} [∀ i b, MeasurableSpace (Ω i b)]

theorem select_observations (μ : ∀ i b, Measure (Ω i b)) [∀ i b, IsProbabilityMeasure (μ i b)]
    (error : ∀ i, ℕ → ℕ → ∀ b, Ω i b → ℝ)
    (h₀ : ∀ i j n b x, 0 ≤ error i j n b x)
    (hm : ∀ i j n b, Measurable (error i j n b))
    (hi : ∀ i j n b, Integrable (error i j n b) (μ i b))
    (hsmall : ∀ j ε, 0 < ε → ∀ᶠ i in l, ∀ n, ∀ᶠ b in (u : Filter B),
      (∫ x, error i j n b x ∂μ i b) ≤ ε)
    (scale : I → ℕ) (hk : Tendsto scale l atTop) (size : B → ℕ)
    (hb : Tendsto size (u : Filter B) atTop)
    (T : ∀ i, ℕ → Event (Ω i)) (hT : ∀ i j b, MeasurableSet (T i j b))
    (ht : ∀ i j, Tendsto (fun b => (μ i b).real (T i j b)) (u : Filter B) (𝓝 1))
    {E : I → Type*} [∀ i, Finite (E i)] (place : ∀ i b, Ω i b → E i) :
    ∃ (x : ∀ i b, Ω i b) (e : ∀ i, E i) (q : I → ℕ → ℕ) (m : I → ℕ),
      Tendsto m l atTop ∧ (∀ i k, k ≤ q i k) ∧
      (∀ i, ∀ᶠ b in (u : Filter B), place i b (x i b) = e i) ∧
      (∀ i j, ∀ᶠ b in (u : Filter B), x i b ∈ T i j b) ∧
      (∀ i k, ∀ᶠ b in (u : Filter B), ∀ j < m i,
        error i j (q i k) b (x i b) < 1 / ((m i : ℝ)+1)) := by
  classical
  let obs i b (x : Ω i b) (a : ℕ × Option ℕ) : ℝ :=
    a.2.elim (if x ∈ T i a.1 b then 1 else 0) (fun n => error i a.1 n b x)
  let Y i b := ↥(Set.range (obs i b))
  let f i b (x : Ω i b) : Y i b := ⟨obs i b x,Set.mem_range_self _⟩
  have hf i b : Measurable (f i b) := by
    apply Measurable.subtype_mk
    refine measurable_pi_lambda _ ?_
    rintro ⟨j,_|n⟩
    · exact Measurable.ite (hT i j b) measurable_const measurable_const
    exact hm i j n b
  let read i b (z : Y i b) : Ω i b := z.property.choose
  have hr i b (z : Y i b) : f i b (read i b z) = z := Subtype.ext z.property.choose_spec
  have hc i b (a : ℕ × Option ℕ) : Measurable (fun z : Y i b => z.val a) :=
    (measurable_pi_apply a).comp measurable_subtype_coe
  let P (i : I) : Trials B :=
    { Ω := Y i
      measurableSpace := fun _ => inferInstance
      μ := fun b => Measure.map (f i b) (μ i b)
      prob := fun b => Measure.isProbabilityMeasure_map (hf i b).aemeasurable
      error := fun j n b z => z.val (j,some n)
      measurable := fun j n b => hc i b (j,some n)
      nonneg := fun j n b z => by rw [← hr i b z]; exact h₀ _ _ _ _ _
      integrable := fun j n b => (integrable_map_measure (hc i b (j,some n)).aestronglyMeasurable
        (hf i b).aemeasurable).mpr (hi i j n b) }
  have he i j n b : (P i).mean j n b = ∫ x, error i j n b x ∂μ i b :=
    integral_map (hf i b).aemeasurable (hc i b (j,some n)).aestronglyMeasurable
  have hs : SmallMeans l u P := by simpa only [SmallMeans,he] using hsmall
  let U i j b : Set (Y i b) := {z | z.val (j,none) = 1}
  have hu i j b : MeasurableSet (U i j b) := measurableSet_eq_fun (hc i b (j,none)) measurable_const
  have hp i j b : f i b ⁻¹' U i j b = T i j b := by
    ext x
    simp [f,U,obs]
  have hv i j b : ((P i).μ b).real (U i j b) = (μ i b).real (T i j b) := by
    change ((Measure.map (f i b) (μ i b)) (U i j b)).toReal = _
    rw [Measure.map_apply (hf i b) (hu i j b),hp]
    rfl
  obtain ⟨z,e,q,m,hm',hq,he',hu',hv'⟩ := hs.select scale hk size hb U hu
    (fun i j => by simp_rw [hv]; exact ht i j) (fun i b z => place i b (read i b z))
  refine ⟨fun i b => read i b (z i b),e,q,m,hm',hq,he',?_,?_⟩
  · intro i j
    filter_upwards [hu' i j] with b hb'
    rw [← hp i j b,Set.mem_preimage,hr]
    exact hb'
  intro i k
  filter_upwards [hv' i k] with b hb' j hj
  have h := hb' j hj
  rw [← hr i b (z i b)] at h
  exact h

end
end ZilberPink.Transport.Replica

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

/-- The scale threshold and the constant are common to all replicas.
Only the cloud threshold may depend on the replica. -/
theorem fits_of_growth {copies : ℕ → ℝ} {cloud : B → ℝ}
    (hn : ∀ n, 0 < copies n) (hb : Tendsto cloud (u : Filter B) atTop)
    (h : Growth F l u copies cloud) :
    ∀ j, ∃ C ≥ (1:ℝ), ∀ᶠ i in l, ∀ n, ∀ᶠ b in (u : Filter B),
      (F i j n b).S.Fits (s i) C (F i j n b).R := by
  intro j
  obtain ⟨C,hC,he⟩ := h j
  refine ⟨C+1,by linarith,he.mono fun i hi n => ?_⟩
  obtain ⟨A,w,c,hw,hy⟩ := hi n
  filter_upwards [hb.eventually ((s i).eventually_fits (hn n) hC A w c hw),hy] with b hfit hf
  obtain ⟨D,hD,hD',hτ,hf,hq,hr,hd,hu⟩ := hf
  exact hfit D hD hD' _ _ _ _ _ hτ hf hq hr hd hu

theorem errors_of_growth {copies : ℕ → ℝ} {cloud : B → ℝ}
    (hn : ∀ n, 0 < copies n) (hb : Tendsto cloud (u : Filter B) atTop)
    (hc : Tendsto (fun i => (s i).cost) l (𝓝 0)) (h : Growth F l u copies cloud) :
    ∀ j ε, 0 < ε → ∀ᶠ i in l, ∀ n, ∀ᶠ b in (u : Filter B),
      (∫ z, (F i j n b).error z ∂(E i b).law) ≤ ε := by
  intro j ε he
  obtain ⟨C,_,hf⟩ := fits_of_growth F hn hb h j
  have hl := hc.const_mul (24*C^2)
  rw [mul_zero] at hl
  filter_upwards [hf,hl.eventually (gt_mem_nhds he)] with i hi hb' n
  filter_upwards [hi n] with b hb''
  refine ((F i j n b).pair hb'').estimate (F i j n b).integrable_error |>.trans ?_
  linarith only [hb',mul_le_mul_of_nonneg_left (s i).rate_le (sq_nonneg C)]

theorem smallMeans_of_growth {copies : ℕ → ℝ} {cloud : B → ℝ}
    (hn : ∀ n, 0 < copies n) (hb : Tendsto cloud (u : Filter B) atTop)
    (hc : Tendsto (fun i => (s i).cost) l (𝓝 0)) (h : Growth F l u copies cloud) :
    SmallMeans l u (trials F) :=
  errors_of_growth F hn hb hc h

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
  select_observations (fun i b => (E i b).law) (fun i j n b => (F i j n b).error)
    (fun i j n b => (F i j n b).nonneg) (fun i j n b => (F i j n b).measurable_error)
    (fun i j n b => (F i j n b).integrable_error)
    (errors_of_growth F hn (tendsto_natCast_atTop_atTop.comp hb) hc h) k hk cloud hb T hm ht place

end Experiment
end
end ZilberPink.Thermal
