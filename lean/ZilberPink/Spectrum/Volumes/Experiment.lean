import ZilberPink.Spectrum.Volumes.Gathering
import ZilberPink.ThermalSelection

/-!
# Reading all replicas from the same two sampled places

The matrix, its labelled pivots, the decomposition of its ordinary
coordinates, the scores and the placements are data fixed before
drawing a sample. They can change with the replica number.
-/

namespace ZilberPink.Spectrum.Adelic

open NumberField Thermal Thermal.Matrices MeasureTheory Filter
open scoped Topology
noncomputable section

structure ScoredMatrix (K : Type*) [Field K] [NumberField K] [Scaling K] where
  q : ℕ
  d : ℕ
  l : ℕ
  κ : Type
  labels : Fintype κ
  eqLabels : DecidableEq κ
  inhabitedLabels : Nonempty κ
  D : κ → Type
  ordinary : ∀ i, Fintype (D i)
  inhabitedFactors : ∀ i, Nonempty (D i)
  e : (∀ i, D i) ≃ Fin d
  T : Matrix (Index q d) (Index l d) K
  σ : K →+* ℂ
  pivot : Pivots (T.map σ)
  height : κ → ℝ
  score : Fin l → ℝ
  bounds : MatrixBounds T

attribute [instance] ScoredMatrix.labels ScoredMatrix.eqLabels ScoredMatrix.inhabitedLabels
  ScoredMatrix.ordinary ScoredMatrix.inhabitedFactors

variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    [MeasurableSpace (InfinitePlace K)] [MeasurableSingletonClass (InfinitePlace K)]
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]

def experiment (μ : ProbabilityMeasure (Evaluation F τ)) {t : Scale}
    (A B : Packet (infiniteLaw μ) t.delta) : Thermal.Experiment t where
  Ω := InfinitePlace K × Evaluation F τ
  measurableSpace := inferInstance
  μ := infiniteLaw μ
  prob := inferInstance
  A := A
  B := B

namespace ScoredMatrix
variable (M : ScoredMatrix K)
    (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (μ : ProbabilityMeasure (Evaluation F τ)) {b : ℝ} (hb : 0 < b)

def law (b : ℝ) : Matrices.Prices (infiniteLaw μ) (M.T.map M.σ) :=
  matrixLaw ht hw hd (fun j => b*M.height j) M.D M.e
    M.σ M.pivot (fun i => b*M.score i) M.bounds μ

local notation "J" => M.law ht hw hd μ
local notation "S₀" => Sectors.dilate (Matrices.Prices.sectors (J b)) hb

def volume (z : InfinitePlace K × Evaluation F τ) :=
  (matrix_volume ht hw hd (fun j => b*M.height j) M.D M.e
    M.σ M.pivot (fun i => b*M.score i) M.bounds μ).choose z / b

theorem volume_limit (z : InfinitePlace K × Evaluation F τ) :
    Tendsto (fun a => (S₀).normalized a z) atTop (𝓝 (M.volume ht hw hd μ (b:=b) z)) :=
  (J b).sectors.dilate_limit hb (matrix_volume ht hw hd _ _ _ _ M.pivot _ M.bounds μ).choose_spec z

include hb in
theorem measurable_volume : Measurable (M.volume ht hw hd μ (b:=b)) := by
  have hv (a : ℝ) : Measurable ((J b).sectors.scored a) := by
    refine measurable_from_prod_countable_right fun v => ?_
    exact (Evaluation.continuous_matrixPrice ht hw M.D M.e
      (Placement.plane (fun j => b*M.height j)) a v
      (power (scored ((M.T.map M.σ).map (atPlace M.σ v)) (fun i => b*M.score i) τ) 1)).measurable
  apply measurable_of_tendsto_metrizable (f := fun n : ℕ => (S₀).normalized (n:ℝ))
  · intro n
    exact ((hv (b*n)).div_const b).sub measurable_const
  exact tendsto_pi_nhds.mpr fun x => (M.volume_limit ht hw hd μ hb x).comp tendsto_natCast_atTop_atTop

def test (hg : AllBridges μ) {t : Scale} (A B : Packet (infiniteLaw μ) t.delta)
    (R : ℝ) (hR : 0 < R) : (experiment μ A B).Test where
  I := Slice (M.T.map M.σ)
  S := S₀
  bridge := (J b).sectors.dilate_bridge hb (sectors_bridge ht hw hd _ _ _ _ M.pivot _ M.bounds μ
    (sector_bridges _ _ _ _ μ hg))
  vol := M.volume ht hw hd μ (b:=b)
  measurable := M.measurable_volume ht hw hd μ hb
  limit := M.volume_limit ht hw hd μ hb
  R := R
  pos := hR

theorem budget_eq : (S₀).budget = M.bounds.total :=
  matrix_budget ht hw hd (fun j => b*M.height j) M.D M.e M.σ M.pivot (fun i => b*M.score i) M.bounds μ

end ScoredMatrix

theorem replica_temperature {n : ℝ} (hn : 0 < n) (B : ℝ) :
    temperature 1 B / Real.sqrt n = temperature n B := by
  rw [temperature, one_mul, temperature, Real.sqrt_mul hn.le, mul_inv_rev, div_eq_mul_inv]

end
end ZilberPink.Spectrum.Adelic

/-!
## Conditioning the matrix estimate

The sample space does not depend on the matrix or on the number of
replicas. The coefficient field may depend on the outer scale. Total
dimension enters the bridge. Only heated dimensions enter the bound
for the common target.
-/

namespace ZilberPink.Spectrum.Adelic

open NumberField Thermal Thermal.Matrices MeasureTheory Filter
open scoped Topology
noncomputable section

variable {K : Type*} [Field K] [NumberField K] [Scaling K]

local instance : MeasurableSpace (InfinitePlace K) := ⊤
local instance {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ} :
    MeasurableSpace (Evaluation F τ) := borel _
local instance {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ} :
    BorelSpace (Evaluation F τ) := ⟨rfl⟩

/-- Common data for one outer parameter and cloud size. -/
structure MatrixRun (K : Type*) [Field K] [NumberField K] [Scaling K]
    (t : Scale) (B : ℝ) where
  pos : 0 < B
  W : Config ℂ → ℝ
  F : ModularFamily K W
  hw : ∀ C, 0 ≤ W C
  hd : ∀ a b, W (Config.pair a b) = dist a b
  μ : ProbabilityMeasure (Evaluation F (temperature 1 B))
  bridge : AllBridges μ
  left : Packet (infiniteLaw μ) t.delta
  right : Packet (infiniteLaw μ) t.delta

namespace ScoredMatrix

def heated (M : ScoredMatrix K) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => M.height j ≠ 0), Real.log (Fintype.card (M.D j))

/-- Numeric controls on the prescribed matrix. The mode offset, log cost
and degree are independent of the sampled places and functionals. -/
structure Controls (M : ScoredMatrix K) (t : Scale) (n B C A w c R D : ℝ) : Prop where
  mode : 0 ≤ D
  cut : temperature n B * D ≤ 2*t.eta*Real.sqrt t.r
  flag : Placement.flagCost M.κ M.q M.l ≤ C
  row : Real.log M.q ≤ C
  signal : t.signal ≤ C*R
  total : Real.log M.d ≤ n*B*C*(t.m+t.r) + w*Real.log (D+1) + c
  price : M.bounds.total ≤ A + C*(1+t.h+t.m)*D
  hot : M.heated ≤ n*B*C*t.r + w*Real.log (D+1) + c
  score : ∀ j, |M.score j| ≤ C*t.signal
  height : ∀ j, |M.height j| ≤ C*temperature n B*t.k

end ScoredMatrix

namespace MatrixRun
variable [IsTotallyComplex K] {t : Scale} {B n : ℝ} (P : MatrixRun K t B)

def experiment : Thermal.Experiment t := Adelic.experiment P.μ P.left P.right

def test (M : ScoredMatrix K) (hn : 0 < n) (R : ℝ) (hr : 0 < R) : P.experiment.Test :=
  M.test (temperature_pos zero_lt_one P.pos) P.hw P.hd P.μ (Real.sqrt_pos.mpr hn)
    P.bridge P.left P.right R hr

variable (M : ScoredMatrix K) (hn : 0 < n) (R : ℝ) (hr : 0 < R)
local notation "U" => P.test M hn R hr

theorem test_temperature : (U).S.tau = temperature n B := replica_temperature hn B

theorem test_budget : (U).S.budget = M.bounds.total :=
  M.budget_eq (temperature_pos zero_lt_one P.pos) P.hw P.hd P.μ (Real.sqrt_pos.mpr hn)

theorem test_center {C : ℝ} (hC : 1 ≤ C) (hτ : temperature n B ≤ 1)
    (hy : ∀ j, |M.height j| ≤ C*temperature n B*t.k) (hs : ∀ j, |M.score j| ≤ C*t.signal)
    (hf : Placement.flagCost M.κ M.q M.l ≤ C)
    (hwgt : (temperature n B)^2 * M.heated ≤ C*t.r) :
    |(U).S.spectrum.center| ≤ (C+(1+C)*C+C^3/2)*t.signal := by
  rw [← replica_temperature hn B] at hτ hy hwgt
  exact matrix_center_dilate (temperature_pos zero_lt_one P.pos) P.hw P.hd _ _ _
    M.σ M.pivot _ M.bounds P.μ t (Real.sqrt_pos.mpr hn) hτ hC hy hs hf hwgt

/-- A single threshold works for every matrix with these numerical controls. -/
theorem eventually_estimate {t : Scale} {n C : ℝ} (hn : 0 < n) (hC : 1 ≤ C)
    (A w c : ℝ) (hw : 0 ≤ w) :
    ∀ᶠ B : ℝ in atTop, ∀ (P : MatrixRun K t B) (M : ScoredMatrix K) (R : ℝ) (hr : 0 < R)
      (D : ℝ), M.Controls t n B C A w c R D →
      let V := P.test M hn R hr
      V.S.Fits t (C+1) R ∧
      (∫ z, V.error z ∂P.experiment.law) ≤ 12*(C+1)^2*t.rate ∧
      |V.S.spectrum.center| ≤ ((C+1)+(1+(C+1))*(C+1)+(C+1)^3/2)*t.signal := by
  filter_upwards [t.eventually_fits hn hC A w c hw,t.dimensions hn C w c hw zero_lt_one]
    with B hfit hdim P M R hr D H
  let V := P.test M hn R hr
  have hτ : V.S.tau = temperature n B := P.test_temperature M hn R hr
  have hf : V.S.Fits t (C+1) R :=
    hfit D H.mode H.cut _ _ _ _ _ hτ H.flag H.row H.signal H.total
      ((P.test_budget M hn R hr).le.trans H.price)
  refine ⟨hf,(V.pair hf).estimate V.integrable_error,?_⟩
  have ht := temperature_pos hn P.pos
  have hg := (hdim D H.mode H.cut _ _ H.total H.hot).2
  apply P.test_center M hn R hr (by linarith) (hτ ▸ hf.temperature)
  · intro j
    linarith only [H.height j,mul_nonneg ht.le t.k_pos.le]
  · intro j
    linarith only [H.score j,t.signal_pos]
  · linarith only [H.flag]
  linarith only [hg,t.r_one]

end MatrixRun
end
end ZilberPink.Spectrum.Adelic
