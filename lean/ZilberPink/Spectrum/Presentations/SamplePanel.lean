import ZilberPink.Spectrum.Presentations.RowQueries

/-!
# Sampling the presentation lattice

At a fixed replica parameter the same sample reads every generator,
using the embedding attached to the sampled place. Heights and scores
are both multiplied by the square root of the replica parameter.
See Appendix A.2 of the manuscript.
-/

namespace ZilberPink.Spectrum.Presentation.Layout
open NumberField Adelic Thermal Thermal.Matrices Filter
noncomputable section
variable {K γ : Type} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K] [Fintype γ]
    {t : Scale}

section
variable (S : Layout K γ) (Q : Query γ) {B : ℝ} (p : MatrixRun K t B)

def reading (n : ℝ) (z : p.experiment.Ω) : Reading γ where
  K := K
  width := p.W
  nonneg := p.hw
  pair := p.hd
  family := p.F
  τ := temperature 1 B
  positive := temperature_pos zero_lt_one p.pos
  eval := z.2
  place := z.1
  κ := S.κ
  h j := Real.sqrt n * S.h j
  D := S.D
  d := S.d
  dim := S.dim
  e := S.e
  W j := (S.W j).map z.1.embedding
  hW j := by
    change (z.1.embedding.mapMatrix (S.W j)).det ≠ 0
    rw [← RingHom.map_det,S.det,map_one]
    exact one_ne_zero

theorem read_price (n R : ℝ) (z : p.experiment.Ω) :
    Q.read (S.reading p n z) (Real.sqrt n * R) = S.price Q p n R z := by
  have h : Rows.original Q.a ((S.reading p n z).W ∘ Q.operand) =
      (Rows.original Q.a (S.operators Q)).map z.1.embedding := by
    ext i j
    simp [reading,operators,Rows.original]
  rw [Query.read,h]
  rfl

end

variable {H : Type*}

def Small (u : Ultrafilter H) (B : H → ℕ) (S : H → Layout K γ) : Prop :=
  ∃ C : ℝ, ∀ᶠ i in (u : Filter H), (Fintype.card (S i).κ : ℝ) ≤ C ∧
    (∑ j, |(S i).h j|) ≤ C / Real.sqrt (B i)

variable {u : Ultrafilter H} {B : H → ℕ} {n R : ℝ}
    (S : H → Layout K γ) (p : ∀ i, MatrixRun K t (B i))
    (hB : Tendsto B (u : Filter H) atTop) (hs : Small u B S)
    (hn : 0 < n) (hr : 0 < R) (z : ∀ i, (p i).experiment.Ω)

def panel : Panel u γ where
  read i := (S i).reading (p i) n (z i)
  R := Real.sqrt n * R
  pos := mul_pos (Real.sqrt_pos.mpr hn) hr
  B i := B i
  large := tendsto_natCast_atTop_atTop.comp hB
  sizes := by
    obtain ⟨C,hC⟩ := hs
    refine ⟨max C (Real.sqrt n * C),?_⟩
    filter_upwards [hC] with i hi
    refine ⟨?_,hi.1.trans (le_max_left _ _),?_⟩
    · change temperature 1 (B i) ≤ _
      simp [temperature,one_div]
    change (∑ j, |Real.sqrt n * (S i).h j|) ≤ _
    simp only [abs_mul,abs_of_nonneg (Real.sqrt_nonneg n),← Finset.mul_sum]
    calc
      _ ≤ Real.sqrt n * (C / Real.sqrt (B i)) :=
        mul_le_mul_of_nonneg_left hi.2 (Real.sqrt_nonneg n)
      _ = (Real.sqrt n * C) / Real.sqrt (B i) := (mul_div_assoc _ _ _).symm
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

theorem panel_price (Q : Query γ) (i : H) :
    Q.read ((panel S p hB hs hn hr z).read i) (panel S p hB hs hn hr z).R =
      (S i).price Q (p i) n R (z i) :=
  (S i).read_price Q (p i) n R (z i)

end
end ZilberPink.Spectrum.Presentation.Layout
