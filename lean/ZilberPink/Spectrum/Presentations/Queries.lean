import ZilberPink.Spectrum.Presentations.MatrixTest
import ZilberPink.Spectrum.Volumes.Selection
import ZilberPink.ArithmeticJets.PaddedRows

/-!
# Choosing arithmetic row tests before sampling

The scalar system, the minor, the operand names and the
scores are independent of the field, cloud size, replicas
and samples. Each layout assigns a determinant-one arithmetic
matrix to every operand. See Appendix A.2 of the manuscript.
-/

namespace ZilberPink.Spectrum.Presentation
open NumberField Adelic Thermal Thermal.Matrices Filter
open scoped Topology
noncomputable section

/-- Scores are in signal units. Zero-row tests contribute zero
and require no sample. -/
structure Query (γ : Type) where
  q : ℕ
  positive : 0 < q
  l : ℕ
  operand : Fin l → γ
  a : Matrix (Fin q) (Fin l) ℚ
  pivot : Fin q ↪ Fin l
  minor : (Rows.minor a pivot).det ≠ 0
  score : Fin l → ℝ

/-- The same ordinary factors, heights and register numbering
are used at both embeddings and for all operands. -/
structure Layout (K γ : Type) [Field K] where
  d : ℕ
  dim : 0 < d
  κ : Type
  [sites : Fintype κ]
  [eqSites : DecidableEq κ]
  [inh : Nonempty κ]
  D : κ → Type
  [factors : ∀ j, Fintype (D j)]
  [inhFactors : ∀ j, Nonempty (D j)]
  e : (∀ j, D j) ≃ Fin d
  h : κ → ℝ
  W : γ → Matrix (Fin d) (Fin d) K
  det : ∀ t, (W t).det = 1
  σ : K →+* ℂ

attribute [instance] Layout.sites Layout.eqSites Layout.inh Layout.factors Layout.inhFactors

namespace Layout
variable {K γ : Type} [Field K] [NumberField K] [Scaling K]
    (S : Layout K γ) (Q : Query γ)

def operators := fun j => S.W (Q.operand j)

abbrev Budget := MatrixBounds (Rows.normalized Q.a Q.pivot (S.operators Q))

def test (b : S.Budget Q) (R : ℝ) : ScoredMatrix K where
  q := Q.q
  l := Q.l
  d := S.d
  κ := S.κ
  labels := S.sites
  eqLabels := S.eqSites
  inhabitedLabels := S.inh
  D := S.D
  ordinary := S.factors
  inhabitedFactors := S.inhFactors
  e := S.e
  T := Rows.normalized Q.a Q.pivot (S.operators Q)
  σ := S.σ
  pivot := Rows.pivots _ _ _ Q.minor (fun _ => S.det _) Q.positive S.dim S.σ
  height := S.h
  score j := R*Q.score j
  bounds := b

variable [IsTotallyComplex K] {t : Scale} {B n R : ℝ}
    (P : MatrixRun K t B) (hn : 0 < n) (hr : 0 < R)

/-- Log volume per row in signal units. A choice of arithmetic
bounds does not enter the reading. -/
def price (n R : ℝ) (z : P.experiment.Ω) :=
  limUnder atTop (z.2.matrixLog (temperature_pos zero_lt_one P.pos) P.hw
    (fun j => Real.sqrt n * S.h j) S.D S.e z.1
    (scored ((Rows.original Q.a (S.operators Q)).map z.1.embedding)
      (fun j => (Real.sqrt n*R)*Q.score j) (temperature 1 B))) / (Real.sqrt n * R)

variable (b : S.Budget Q)
local notation "M" => S.test Q b R
local notation "T" => P.test M hn R hr

/-- Remove the dilation of the hub parameter before taking its limit. -/
theorem price_eq (z : P.experiment.Ω) :
    S.price Q P n R z =
      ((T).vol z + temperature n B / Q.q * Real.log ‖((Rows.minor Q.a Q.pivot).det:ℂ)‖) / R := by
  let f := z.2.matrixLog (temperature_pos zero_lt_one P.pos) P.hw
    (fun j => Real.sqrt n * S.h j) S.D S.e z.1
    (scored ((Rows.original Q.a (S.operators Q)).map z.1.embedding)
      (fun j => (Real.sqrt n*R)*Q.score j) (temperature 1 B))
  let c := (T).vol z + temperature n B / Q.q * Real.log ‖((Rows.minor Q.a Q.pivot).det:ℂ)‖
  have hp := Real.sqrt_pos.mpr hn
  have hx : Tendsto (P.originalLog M Q.a (S.operators Q) n z) atTop (𝓝 c) :=
    P.original_limit M hn R hr Q.a Q.pivot (S.operators Q) Q.minor (fun _ => S.det _) rfl z
  have hf : Tendsto f atTop (𝓝 (Real.sqrt n * c)) := by
    have hy := (hx.comp (tendsto_id.const_mul_atTop (inv_pos.mpr hp))).const_mul (Real.sqrt n)
    refine hy.congr' (Eventually.of_forall fun r => ?_)
    change Real.sqrt n * (z.2.matrixLog _ _ (fun j => Real.sqrt n * S.h j) S.D S.e z.1
      (scored ((Rows.original Q.a (S.operators Q)).map z.1.embedding)
        (fun j => Real.sqrt n*(R*Q.score j)) (temperature 1 B))
        (Real.sqrt n * ((Real.sqrt n)⁻¹*r)) / Real.sqrt n) = f r
    rw [mul_div_cancel₀ _ hp.ne',← mul_assoc (Real.sqrt n),mul_inv_cancel₀ hp.ne',one_mul]
    simp only [f,mul_assoc]
  change limUnder atTop f / (Real.sqrt n * R) = c / R
  rw [hf.limUnder_eq,mul_div_mul_left _ _ hp.ne']

theorem difference (x : P.experiment.Sample) :
    |S.price Q P n R x.1.val - S.price Q P n R x.2.val| ≤ (T).error x := by
  rw [S.price_eq Q P hn hr b,S.price_eq Q P hn hr b,← sub_div,add_sub_add_right_eq_sub,
    abs_div,abs_of_pos hr]
  exact (T).difference x

end Layout
end
end ZilberPink.Spectrum.Presentation

/-! ## Testing a padded register -/

namespace ZilberPink.CauchyGate.WireProgram.Cloud
open Trace Entropy FrameTaylor NumberField Thermal Precision.LineApprox
open Spectrum Spectrum.Presentation
noncomputable section
set_option synthInstance.maxSize 4096
variable {γ : Type} {L : FieldOfConstants} [NumberField L] [Scaling L]
    (D : Type) [Fintype D] [DecidableEq D] (t s N d c : ℕ) [NeZero d]
    (slot : Fin 4) (σ : L →+* ℂ) (y : Channel c → ℝ)
    (V : γ → Matrix (Fin (Fintype.card (Index D t s N d c)))
      (Fin (Fintype.card (Index D t s N d c))) L)
    (hV : ∀ j, (V j).det = 1)

def queryLayout : Layout L γ where
  d := Fintype.card (Index D t s N d c)
  dim := Fintype.card_pos
  κ := Option (Channel c)
  D := Parts D t s N d c
  factors _ := inferInstance
  inhFactors _ := inferInstance
  e := (layout D t s N d c slot).trans (Fintype.equivFin _)
  h := placement y
  W := V
  det := hV
  σ := σ

variable (a : Query γ) {S : Finset L} {b : FinitePlace L → ℝ} {E C₀ H : ℝ}
    {Q K m : ℕ} {k : γ → ℕ}
    (h : ∀ j, PlaceBounds S b E C₀ H Q (k j) d (m*d) (V j)) (hk : ∀ j, k j ≤ K)
    (hQ : 0 < Q) (hE : 0 ≤ E) (hb : ∀ v, 1 ≤ b v) (hs : Function.HasFiniteMulSupport b)
local notation "U" => queryLayout D t s N d c slot σ y V hV

def queryBudget : (U).Budget a :=
  Rows.budget a.a a.pivot (V ∘ a.operand) (fun j => h (a.operand j))
    (fun j => hk (a.operand j)) hQ hE hb hs

local notation "B₀" => queryBudget D t s N d c slot σ y V hV a h hk hQ hE hb hs

/-- The query test uses the exact placement, score and arithmetic
bounds of the padded register in `scored_controls`. -/
theorem query_test (R : ℝ) :
    (U).test a B₀ R = scored D t s N d c slot σ y (fun j => R*a.score j)
      a.a a.pivot (V ∘ a.operand) a.minor (fun j => hV (a.operand j)) a.positive
      (fun j => h (a.operand j)) (fun j => hk (a.operand j)) hQ hE hb hs := rfl

theorem query_controls (u : Thermal.Scale) {n B : ℕ} (hN : N = n*B)
    {C A₀ w c₀ R : ℝ}
    (hcut : temperature n B * d ≤ 2*u.eta*Real.sqrt u.r)
    (hf : Real.log a.q + ((c+1)*8+1 : ℕ)*Real.log a.l ≤ C) (hr : u.signal ≤ C*R)
    (htot : (Fintype.card (Wire D) * ((t+s)+(c+1)*(t+8*s)) : ℕ)*Real.log 2 ≤ C*(u.m+u.r))
    (hhot : (Fintype.card (Wire D) * ((c+1)*8*s) : ℕ)*Real.log 2 ≤ C*u.r)
    (hw : (c+1 : ℕ) ≤ w) (hc : (c+1 : ℕ)*Real.log 2 ≤ c₀)
    (hoff : Rows.meanOffset a.a a.pivot K E b ≤ A₀) (ha : slope S Q K m ≤ C*(1+u.h+u.m))
    (hz : ∀ j, |R*a.score j| ≤ C*u.signal) (hy : ∀ j, |y j| ≤ C*temperature n B*u.k) :
    ((U).test a B₀ R).Controls u n B C A₀ w c₀ R d := by
  rw [query_test]
  exact scored_controls D t s N d c slot σ y _ _ _ _ _ _ _ _ _ hQ hE hb hs u hN
    hcut hf hr htot hhot hw hc hoff ha hz hy

end
end ZilberPink.CauchyGate.WireProgram.Cloud
