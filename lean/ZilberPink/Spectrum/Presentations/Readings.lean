import ZilberPink.Spectrum.Presentations.FormulaVolume
import ZilberPink.Spectrum.Presentations.Metric
import ZilberPink.Spectrum.Presentations.Expressions

/-!
# Evaluating a formula in the presentation lattice

At each scale a single place and a single set of cloud matrices
serve every formula. Scores are in units of R and volumes in
units of dR. See §§B2–B3 of OpenAI, *Adelic comparison for
tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open NumberField Filter
noncomputable section

/-- One choice of matrices and a local functional for a fixed catalogue. -/
structure Reading (γ : Type) [Fintype γ] where
  K : Type
  [field : Field K]
  [number : NumberField K]
  [weights : Scaling K]
  [complex : IsTotallyComplex K]
  width : Config ℂ → ℝ
  nonneg : ∀ C, 0 ≤ width C
  pair : ∀ a b, width (Config.pair a b) = dist a b
  family : ModularFamily K width
  τ : ℝ
  positive : 0 < τ
  eval : Adelic.Evaluation family τ
  place : InfinitePlace K
  κ : Type
  [sites : Fintype κ]
  [dec : DecidableEq κ]
  [inh : Nonempty κ]
  h : κ → ℝ
  D : κ → Type
  [finiteD : ∀ j, Fintype (D j)]
  d : ℕ
  dim : 0 < d
  e : (∀ j, D j) ≃ Fin d
  W : γ → Matrix (Fin d) (Fin d) ℂ
  hW : ∀ t, (W t).det ≠ 0

attribute [instance] Reading.field Reading.number Reading.weights Reading.complex Reading.sites
  Reading.dec Reading.inh Reading.finiteD

def Reading.data {γ : Type} [Fintype γ] (H : Reading γ) : Data :=
  matrixData H.eval H.positive H.nonneg H.pair H.h H.place H.D H.e H.W H.hW

structure Panel {α : Type*} (L : Ultrafilter α) (γ : Type) [Fintype γ] where
  read : α → Reading γ
  R : ℝ
  pos : 0 < R
  B : α → ℝ
  large : Tendsto B (L : Filter α) atTop
  sizes : ∃ C : ℝ, ∀ᶠ i in (L : Filter α), (read i).τ ≤ 1/Real.sqrt (B i) ∧
    (Fintype.card (read i).κ : ℝ) ≤ C ∧ (∑ j, |(read i).h j|) ≤ C/Real.sqrt (B i)

variable {α : Type*} {L : Ultrafilter α} {γ : Type} [Fintype γ]

theorem Formula.atom_scale (t : γ) (d : ℕ) (u : ℝ) :
    (Formula.atom t d 0).scale u = Formula.atom t d u := by
  classical
  unfold System.scale Formula.atom
  congr 1
  ext i x
  rcases i with i | v
  · exact Empty.elim i
  simp [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,mul_ite]

namespace Panel
variable (P : Panel L γ)

def scales : Scales (L : Filter α) where
  P i := (P.read i).data
  s i := (P.read i).d * P.R
  pos i := mul_pos (Nat.cast_pos.mpr (P.read i).dim) P.pos
  B := P.B
  large := P.large
  sizes := P.sizes

abbrev V (i : α) := Fin (P.read i).d

abbrev space := (P.scales.calculus P.V).Space

theorem scale_dim (i : α) : P.scales.s i = Fintype.card (P.V i) * P.R := by
  rw [Fintype.card_fin]; rfl

def lattice : Shifted L P.space := P.scales.shifted P.V P.pos P.scale_dim

def run (e : Expr γ) : Family P.scales P.V where
  sys i := e.tree.system (P.read i).d (fun x => P.R * e.score x) (P.read i).τ
  size := by
    let n := Fintype.card (Sigma e.tree.μ)
    refine ⟨n / P.R,1,?_⟩
    filter_upwards [P.large.eventually (eventually_ge_atTop (n : ℝ))] with i hi
    change (n : ℝ) ≤ (P.B i + 1)^1 ∧
      (Fintype.card (Σ _ : Sigma e.tree.μ, Fin (P.read i).d) : ℝ) ≤
        (n / P.R) * ((P.read i).d * P.R)
    refine ⟨by linarith only [hi],?_⟩
    rw [Fintype.card_congr (Equiv.sigmaEquivProd _ _),Fintype.card_prod,
      Fintype.card_fin,Nat.cast_mul,mul_left_comm,div_mul_cancel₀ _ P.pos.ne',mul_comm]

def generator (t : γ) : P.space := (P.scales.calculus P.V).point (P.run (Expr.leaf t))

theorem point_run (e : Expr γ) :
    (P.scales.calculus P.V).point (P.run e) = e.eval P.lattice P.generator := by
  rcases e with ⟨a,s⟩
  induction a with
  | leaf t =>
    change (P.scales.calculus P.V).point _ = (P.scales.calculus P.V).point
      ((P.run (Expr.leaf t)).shift (P.R * s (Formula.first t)))
    apply congrArg (P.scales.calculus P.V).point
    apply Family.ext
    funext i
    change Formula.atom t (P.read i).d (P.R * s (Formula.first t) / (P.read i).τ) =
      (Formula.atom t (P.read i).d (P.R * 0 / (P.read i).τ)).scale _
    rw [mul_zero,zero_div,Formula.atom_scale]
    rfl
  | join a b ha hb =>
    exact congrArg₂ (· ⊔ ·) (ha (Formula.leftScore s)) (hb (Formula.rightScore s))
  | meet a b ha hb =>
    exact congrArg₂ (· ⊓ ·) (ha (Formula.leftScore s)) (hb (Formula.rightScore s))

theorem value_run (e : Expr γ) : P.lattice.v (e.eval P.lattice P.generator) = (P.run e).value := by
  rw [← P.point_run]
  rfl

end Panel
end
end ZilberPink.Spectrum.Presentation
