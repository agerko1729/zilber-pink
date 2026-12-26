import ZilberPink.Spectrum.Presentations.Maps
import ZilberPink.Spectrum.Presentations.Inclusion

/-!
# Evaluating a linear system

One place and one functional serve the whole list of generators
at a fixed cloud size. Keep both the corrected and original
volumes until after taking differences. See §§B1–B2 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open NumberField
noncomputable section

/-- The local choices at one cloud size. The existence of the modular
family is a mathematical hypothesis. -/
structure Data where
  K : Type
  [field : Field K]
  [number : NumberField K]
  [weights : Scaling K]
  [complex : IsTotallyComplex K]
  width : Config ℂ → ℝ
  nonneg : ∀ C, 0 ≤ width C
  pair : ∀ x y, width (Config.pair x y) = dist x y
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
  γ : Type
  [types : Fintype γ]
  X : γ → Type
  D : γ → κ → Type
  [finiteX : ∀ t, Fintype (X t)]
  [finiteD : ∀ t j, Fintype (D t j)]
  generator : ∀ t, Matrix (X t) (∀ j, D t j) ℂ
  full : ∀ t, Full (generator t)

attribute [instance] Data.field Data.number Data.weights Data.complex Data.sites Data.dec Data.inh
  Data.types Data.finiteX Data.finiteD

namespace Data
variable (P : Data) {V : Type} [Fintype V] (A B : System P.X V)

def assignment := A.rows * copies P.X P.D P.generator A.μ

theorem assignment_full : Full (P.assignment A) :=
  A.full.mul (copies_full _ _ _ _ P.full)

def count := Fintype.card (Sigma A.μ)
def dimension := Fintype.card (Register P.X A.μ)

theorem dimension_joint : Fintype.card (A.I ⊕ V) ≤ P.dimension A :=
  A.full.symm.le.trans A.rows.rank_le_card_width

theorem count_join : P.count (A.join B) = P.count A + P.count B := by
  unfold count
  change Fintype.card (Sigma fun t => A.μ t ⊕ B.μ t) = _
  simp only [Fintype.card_sigma,Fintype.card_sum,Finset.sum_add_distrib]

theorem dimension_join : P.dimension (A.join B) = P.dimension A + P.dimension B := by
  exact (Fintype.card_congr (splitRegister P.X A.μ B.μ)).trans Fintype.card_sum

def original :=
  P.eval.ppVolume P.positive P.nonneg P.h P.place (Alphabet P.D A.μ) (P.assignment A)

variable (s : ℝ)

def volume :=
  P.eval.presented P.positive P.nonneg P.h P.place s (Alphabet P.D A.μ) (P.assignment A)

theorem correction {C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) (hn : (P.dimension A : ℝ) ≤ C*s) :
    |P.original A - P.volume A s| / s ≤ 2 * (∑ j, |P.h j|) * (1+C^2) :=
  P.eval.presented_error P.positive P.nonneg P.pair P.h P.place _ _ hs hC
    ((Nat.cast_le.mpr (P.dimension_joint A)).trans hn)

local notation "J" => Presentation.pair (Alphabet P.D A.μ) (Alphabet P.D B.μ)
  (P.assignment A) (P.assignment B)
local notation "f" => P.eval.presented P.positive P.nonneg P.h P.place s

theorem volume_join : P.volume (A.join B) s = f _ (joinRows 1 J) :=
  P.eval.presented_join_copies P.positive P.nonneg P.h P.place s P.X P.D P.generator _ _
    A.rows B.rows 1

theorem volume_meet : P.volume (A.meet B) s = f _ (mix (-1) J) :=
  P.eval.presented_meet_copies P.positive P.nonneg P.h P.place s P.X P.D P.generator _ _
    A.rows B.rows

theorem valuation :
    P.volume (A.join B) s + P.volume (A.meet B) s = P.volume A s + P.volume B s := by
  rw [volume_join,volume_meet]
  exact P.eval.presented_valuation P.positive P.nonneg P.pair P.h P.place s _ _ _ _
    (P.assignment_full A) (P.assignment_full B)

theorem le_join : P.volume A s ≤ P.volume (A.join B) s ∧
    P.volume B s ≤ P.volume (A.join B) s := by
  rw [volume_join]
  exact max_le_iff.mp (P.eval.presented_bounds P.positive P.nonneg P.pair P.h P.place s _ _ _ _
    (P.assignment_full A) (P.assignment_full B)).1

theorem volume_scale (a : ℝ) :
    P.volume (A.scale (a/P.τ)) s = P.volume A s + Fintype.card V * a := by
  classical
  let R := Matrix.fromBlocks (1 : Matrix A.I A.I ℂ) 0 0
    ((Real.exp (a/P.τ) : ℂ) • (1 : Matrix V V ℂ))
  change f _ (R*A.rows*copies P.X P.D P.generator A.μ) = _
  rw [Matrix.mul_assoc]
  exact P.eval.presented_scale P.positive P.nonneg P.pair P.h P.place s _ _ (P.assignment_full A) a


theorem comparison {C B₀ b : ℝ} {d : ℕ} (hB : 2 ≤ B₀) (ht : P.τ ≤ 1 / Real.sqrt B₀)
    (hp : ∑ j, |P.h j| ≤ C / Real.sqrt B₀) (hk : (Fintype.card P.κ : ℝ) ≤ C)
    (hA : (P.count A : ℝ) ≤ (B₀+1)^d) (hB' : (P.count B : ℝ) ≤ (B₀+1)^d)
    (hs : 0 < s) (hm : (P.dimension (A.join B) : ℝ) ≤ C*s)
    (hb : 1 ≤ b) (hi : A.Literal B b) :
    (P.volume (A.join B) s - P.volume B s)/s ≤ Adelic.Evaluation.inclusionCost C B₀ P.τ b d := by
  obtain ⟨c,hc,he⟩ := hi.preserves P.D P.generator
  have hw : (Fintype.card (Register P.X A.μ ⊕ Register P.X B.μ):ℝ) ≤ C*s := by
    rw [dimension_join] at hm
    rwa [Fintype.card_sum]
  have h := P.eval.literal_inclusion P.positive P.nonneg P.pair P.h P.place P.X P.D P.generator
    P.full A.μ B.μ A.rows B.rows A.full B.full c he hB ht hp hk hA hB' hs hw hb hc
  rw [volume_join]
  exact (div_le_div_of_nonneg_right ((P.eval.directedGap_le_ppGap P.positive P.nonneg
    P.pair P.h P.place s _ _ (P.assignment A) (P.assignment B)).trans (le_abs_self _)) hs.le).trans h

end Data
end
end ZilberPink.Spectrum.Presentation
