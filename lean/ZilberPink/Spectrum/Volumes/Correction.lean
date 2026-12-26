import ZilberPink.ArithmeticJets.Rows
import ZilberPink.Spectrum.Volumes.Determinant
import ZilberPink.Spectrum.Volumes.Experiment
import ZilberPink.Spectrum.Volumes.Packets

/-!
# Row operations on a matrix with distributed columns

The hub carries the entire row index. At power one,
evaluating that index at zero identifies the two row
formats and preserves the determinant.
-/

namespace ZilberPink.Spectrum.Raw
open Thermal Thermal.Matrices Function
noncomputable section
variable {q d l p : ℕ}

private def rowIndex : (Fin 1 → Matrices.Index q d) ≃ Matrices.Index q d where
  toFun x := x 0
  invFun x _ := x
  left_inv x := funext fun i => congrArg x (Subsingleton.elim 0 i)
  right_inv _ := rfl

def boxRow (G : Mat q d q) : MatPower q d q 1 := G.submatrix rowIndex rowIndex

@[simp] theorem boxRow_det (G : Mat q d q) : (boxRow G).det = G.det :=
  Matrix.det_submatrix_equiv_self rowIndex G

private theorem power_mul_one (G : Mat q d q) (T : Mat q d l) :
    Thermal.power (G*T) 1 = boxRow G * Thermal.power T 1 := by
  ext x y
  simp only [Thermal.power,Fin.prod_univ_one,Matrix.mul_apply]
  exact (rowIndex.sum_comp (fun i => G (x 0) i * T i (y 0))).symm

variable {κ : Type} [Fintype κ] [Nonempty κ]
    (D : κ → Type) [∀ i, Fintype (D i)] (e : (∀ i, D i) ≃ Fin d)

theorem box_power_ne {T : Mat q d l} (hT : T ≠ 0) : (box D e (Thermal.power T 1)).val ≠ 0 := by
  intro h
  apply hT
  ext i j
  have he := box_entry D e (Thermal.power T 1) (fun _ => i) (fun _ => j)
  rw [h,Pi.zero_apply] at he
  simpa [Thermal.power] using he.symm

variable [DecidableEq κ]

theorem box_mul (G : MatPower q d q p) (B : MatPower q d l p) :
    box D e (G*B) = (box D e B).actRow none G := by
  apply congrArg (box D e B).replace
  funext x
  change (box D e (G*B)).val x = ∑ j, G (x none) j * (box D e B).val (update x none j)
  by_cases h : ∃ w, ∀ i, (x (some i)).1 = w
  · obtain ⟨w,hw⟩ := h
    rw [box_eval D e _ x w hw,Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (G (x none) j * ·) (box_eval D e B (update x none j) w hw).symm
  rw [box_off D e _ x h]
  refine (Finset.sum_eq_zero fun j _ => ?_).symm
  exact mul_eq_zero_of_right _ (box_off D e B (update x none j) h)

theorem box_actRow (G : Mat q d q) (T : Mat q d l) :
    box D e (Thermal.power (G*T) 1) = (box D e (Thermal.power T 1)).actRow none (boxRow G) := by
  rw [power_mul_one,box_mul]

end
end ZilberPink.Spectrum.Raw

/-!
## Undoing the pivot normalization

The inverse correction has a determinant shift depending only on the
scalar minor and the number of rows. Scores can be applied before or
after the correction at every embedding.
-/

namespace ZilberPink.Thermal.Rows
open Matrices
noncomputable section

variable {K : Type} [Field K] {q d l : ℕ}
  (A : Matrix (Fin q) (Fin l) ℚ) (p : Fin q ↪ Fin l) (V : Fin l → Matrix (Fin d) (Fin d) K)

/-- Recover the original scored rows and the shift per row coordinate. -/
theorem undo_pivots (hp : (minor A p).det ≠ 0) (hV : ∀ j, (V j).det = 1)
    (hq : 0 < q) (hd : 0 < d) (σ : K →+* ℂ) (s : Fin l → ℝ) (τ : ℝ) :
    let G := ((correction A p V).map σ)⁻¹
    let X := scored ((normalized A p V).map σ) s τ
    G.det ≠ 0 ∧
    1/(q*d:ℝ)*Real.log ‖G.det‖ = 1/(q:ℝ)*Real.log ‖((minor A p).det:ℂ)‖ ∧
    scored ((original A V).map σ) s τ = G * X ∧ X ≠ 0 := by
  haveI : CharZero K := ⟨fun a b h =>
    Nat.cast_injective (R := ℂ) (by simpa using congrArg σ h)⟩
  let M := (correction A p V).map σ
  have hm : M.det = ((minor A p).det:ℂ)⁻¹ ^ d := by
    simpa only [Fintype.card_fin] using det_correction_map A p V hV σ
  have hu : M.det ≠ 0 := by
    rw [hm]
    exact pow_ne_zero _ (inv_ne_zero (Rat.cast_ne_zero.mpr hp))
  have hi : M⁻¹.det = ((minor A p).det:ℂ)^d := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv, hm, inv_pow, inv_inv]
  refine ⟨?_,?_,?_,?_⟩
  · rw [hi]
    exact pow_ne_zero _ (Rat.cast_ne_zero.mpr hp)
  · rw [hi, norm_pow, Real.log_pow]
    field_simp
  · rw [normalized_scored, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu),
      Matrix.one_mul]
  intro he
  let i : Index q d := (⟨0,hq⟩,⟨0,hd⟩)
  have hx := congrArg (fun T : Mat q d l => T i (p i.1,i.2)) he
  change (Real.exp (s (p i.1) / τ):ℂ) * σ (normalized A p V i (p i.1,i.2)) = 0 at hx
  rw [normalized_pivot A p V hp hV] at hx
  simp at hx

end
end ZilberPink.Thermal.Rows

/-!
## Volume before and after pivot normalization

The original scored matrix has the same limit as the matrix with
identity pivot blocks, up to a scalar correction independent of
the place and of the sampled local functional.
-/

namespace ZilberPink.Spectrum.Adelic

open Thermal Thermal.Matrices NumberField MeasureTheory Filter
open scoped Topology
noncomputable section

variable {K : Type} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b) {q d l : ℕ}
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ)
    (D : κ → Type) [∀ i, Fintype (D i)] (e : (∀ i, D i) ≃ Fin d) (v : InfinitePlace K)

namespace Evaluation
def matrixLog (T : Mat q d l) : ℝ → ℝ :=
  U.hubLog ht hw (Placement.plane h) v (Raw.box D e (power T 1))

local notation "L" => U.matrixLog ht hw h D e v

include hd in
theorem matrixLog_determinant (G : Mat q d q) (T : Mat q d l)
    (hG : G.det ≠ 0) (hT : T ≠ 0) {c : ℝ} (hc : Tendsto (L T) atTop (𝓝 c)) :
    Tendsto (L (G*T)) atTop (𝓝 (c + τ/(q*d:ℝ)*Real.log ‖G.det‖)) := by
  let X := Raw.box D e (power T 1)
  letI : DecidableEq (X.site none) := (inferInstance : DecidableEq (Fin 1 → Matrices.Index q d))
  let G' : Matrix (X.site none) (X.site none) ℂ := Raw.boxRow G
  have hdet : G'.det = G.det := Raw.boxRow_det G
  have hg := U.hubLog_determinant ht hw hd h v X (Raw.box_power_ne D e hT) hc
    G' (hdet.trans_ne hG)
  have hn : Fintype.card (X.site none) = q*d := by
    change Fintype.card (Fin 1 → Matrices.Index q d) = _
    simp [Matrices.Index]
  rw [hn, Nat.cast_mul, hdet] at hg
  unfold matrixLog
  rw [Raw.box_actRow]
  exact hg

include hd in
theorem matrixLog_original (A : Matrix (Fin q) (Fin l) ℚ) (p : Fin q ↪ Fin l)
    (T : Fin l → Matrix (Fin d) (Fin d) K) (hp : (Rows.minor A p).det ≠ 0)
    (hT : ∀ j, (T j).det = 1) (hq : 0 < q) (hD : 0 < d)
    (σ : K →+* ℂ) (s : Fin l → ℝ) {y : ℝ}
    (hy : Tendsto (L (scored ((Rows.normalized A p T).map σ) s τ)) atTop (𝓝 y)) :
    Tendsto (L (scored ((Rows.original A T).map σ) s τ)) atTop
      (𝓝 (y + τ/(q:ℝ)*Real.log ‖((Rows.minor A p).det:ℂ)‖)) := by
  obtain ⟨hg,he,ht',hx⟩ := Rows.undo_pivots A p T hp hT hq hD σ s τ
  rw [ht']
  convert U.matrixLog_determinant ht hw hd h D e v _ _ hg hx hy using 2
  linear_combination -τ*he

end Evaluation

variable [∀ i, Nonempty (D i)] {T : Matrix (Matrices.Index q d) (Matrices.Index l d) K}
    (σ : K →+* ℂ) (P : Pivots (T.map σ)) (s : Fin l → ℝ) (B : MatrixBounds T)
    [MeasurableSpace (InfinitePlace K)] [MeasurableSingletonClass (InfinitePlace K)]
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ))

local notation "J" => matrixLaw ht hw hd h D e σ P s B μ

theorem normalized_matrixLog (a : ℝ) (z : InfinitePlace K × Evaluation F τ) :
    (J).sectors.normalized a z =
      z.2.matrixLog ht hw h D e z.1 (scored (T.map z.1.embedding) s τ) a := by
  change (z.2.matrixPrice ht hw D e (Placement.plane h) a z.1).scoredValue
    ((T.map σ).map (atPlace σ z.1)) s - (a + τ/2)*(Real.log d + Real.log q) = _
  rw [map_atPlace,LocalPrice.scoredValue,Evaluation.matrixPrice_value]
  unfold Evaluation.matrixLog Evaluation.hubLog
  change _ = _ - (a+τ/2)*Real.log (Fintype.card (Fin 1 → Matrices.Index q d))
  have hq : (q:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.row.ne'
  have hd' : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr P.dim.ne'
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
      pow_one,Nat.cast_mul,Real.log_mul hq hd',add_comm (Real.log q)]

end
end ZilberPink.Spectrum.Adelic

/-!
## Reading the original matrix on the selected sample

The scalar correction to both readings is the same. The formula
uses the original real scores and placements in replica units.
-/

namespace ZilberPink.Spectrum.Adelic.ScoredMatrix
open NumberField Thermal Thermal.Matrices MeasureTheory Filter
open scoped Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    (M : ScoredMatrix K) {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
    [MeasurableSpace (InfinitePlace K)] [MeasurableSingletonClass (InfinitePlace K)]
    [MeasurableSpace (Evaluation F τ)] [BorelSpace (Evaluation F τ)]
    (μ : ProbabilityMeasure (Evaluation F τ))
    {b : ℝ} (hb : 0 < b) (A : Matrix (Fin M.q) (Fin M.l) ℚ) (p : Fin M.q ↪ Fin M.l)
    (T : Fin M.l → Matrix (Fin M.d) (Fin M.d) K) (hp : (Rows.minor A p).det ≠ 0)
    (hT : ∀ j, (T j).det = 1) (hM : M.T = Rows.normalized A p T)
    (z : InfinitePlace K × Evaluation F τ)

def originalLog (b r : ℝ) :=
  z.2.matrixLog ht hw (fun j => b*M.height j) M.D M.e z.1
    (scored ((Rows.original A T).map z.1.embedding) (fun i => b*M.score i) τ) (b*r) / b

include hp hT hM hb in
theorem original_limit :
    Tendsto (M.originalLog ht hw A T z b) atTop
      (𝓝 (M.volume ht hw hd μ (b:=b) z + (τ/b)/(M.q:ℝ)*Real.log ‖((Rows.minor A p).det:ℂ)‖)) := by
  let h := fun j => b*M.height j
  let s := fun i => b*M.score i
  let hv := matrix_volume ht hw hd h M.D M.e M.σ M.pivot s M.bounds μ
  have he : Tendsto (z.2.matrixLog ht hw h M.D M.e z.1
      (scored ((Rows.normalized A p T).map z.1.embedding) s τ)) atTop (𝓝 (hv.choose z)) := by
    rw [← hM]
    exact (hv.choose_spec z).congr' (Eventually.of_forall fun r =>
      normalized_matrixLog ht hw hd h M.D M.e M.σ M.pivot s M.bounds μ r z)
  have ho := z.2.matrixLog_original ht hw hd h M.D M.e z.1 A p T hp hT
    M.pivot.row M.pivot.dim z.1.embedding s he
  have hr := (ho.comp (tendsto_id.const_mul_atTop hb)).div_const b
  rw [add_div,show τ/(M.q:ℝ)*Real.log ‖((Rows.minor A p).det:ℂ)‖ / b =
      (τ/b)/(M.q:ℝ)*Real.log ‖((Rows.minor A p).det:ℂ)‖ by ring] at hr
  exact hr

end
end ZilberPink.Spectrum.Adelic.ScoredMatrix

namespace ZilberPink.Spectrum.Adelic.MatrixRun
open NumberField Thermal MeasureTheory Filter
open scoped Topology
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {t : Scale} {n B : ℝ} (P : MatrixRun K t B)
    (M : ScoredMatrix K) (hn : 0 < n) (R : ℝ) (hr : 0 < R)
    (A : Matrix (Fin M.q) (Fin M.l) ℚ) (p : Fin M.q ↪ Fin M.l)
    (T : Fin M.l → Matrix (Fin M.d) (Fin M.d) K) (hp : (Rows.minor A p).det ≠ 0)
    (hT : ∀ j, (T j).det = 1) (hM : M.T = Rows.normalized A p T)

def originalLog (n : ℝ) (z : P.experiment.Ω) :=
  M.originalLog (temperature_pos zero_lt_one P.pos) P.hw A T z (Real.sqrt n)

local notation "V" => P.test M hn R hr

include hp hT hM in
theorem original_limit (z : P.experiment.Ω) :
    Tendsto (P.originalLog M A T n z) atTop
      (𝓝 ((V).vol z + temperature n B/(M.q:ℝ)*Real.log ‖((Rows.minor A p).det:ℂ)‖)) := by
  letI : MeasurableSpace (InfinitePlace K) := ⊤
  borelize (Evaluation P.F (temperature 1 B))
  rw [← replica_temperature hn B]
  exact M.original_limit (temperature_pos zero_lt_one P.pos) P.hw P.hd P.μ
    (Real.sqrt_pos.mpr hn) A p T hp hT hM z

include hp hT hM in
/-- The quantity controlled by simultaneous selection bounds the
difference for the original operands, including the scalar minor. -/
theorem original_difference (x : P.experiment.Sample) :
    |limUnder atTop (P.originalLog M A T n x.1.val) -
      limUnder atTop (P.originalLog M A T n x.2.val)| / R ≤ (V).error x := by
  have he := P.original_limit M hn R hr A p T hp hT hM
  rw [(he _).limUnder_eq,(he _).limUnder_eq,add_sub_add_right_eq_sub]
  exact (V).difference x

/-- Keeping the scalar system fixed for a test makes its additive
correction negligible at every fixed replica. -/
theorem fixed_minor_limit {q l : ℕ} (a : Matrix (Fin q) (Fin l) ℚ)
    (f : Fin q ↪ Fin l) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun b => temperature m b/(q:ℝ)*Real.log ‖((Rows.minor a f).det:ℂ)‖)
      atTop (𝓝 0) := by
  simpa only [zero_div,zero_mul] using
    ((temperature_limit hm).div_const (q:ℝ)).mul_const (Real.log ‖((Rows.minor a f).det:ℂ)‖)

end
end ZilberPink.Spectrum.Adelic.MatrixRun
