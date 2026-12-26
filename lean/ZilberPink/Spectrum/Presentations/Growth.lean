import ZilberPink.Spectrum.Presentations.Sampling

/-!
# Growth bounds for paired volume comparisons

The common center cancels in `Layout.difference`. The selection in
Appendix A.2 needs only the total dimension and the arithmetic cost,
together with the cutoff, the signal scale and a bound on the number
of sites. The latter controls flags for every fixed scalar query.
The separate smallness condition for constructing panels remains in
`Experiments.small`.
-/

namespace ZilberPink.Spectrum.Presentation
open Adelic Thermal Filter Transport
noncomputable section

namespace Layout
variable {K γ : Type} [Field K] [NumberField K] [Scaling K]

/-- The only query-dependent input is the bound on the arithmetic budget. -/
structure Costs (S : Layout K γ) (Q : Query γ) (b : S.Budget Q)
    (t : Scale) (n B C A w c R D : ℝ) : Prop where
  mode : 0 ≤ D
  cut : temperature n B * D ≤ 2*t.eta*Real.sqrt t.r
  sites : (Fintype.card S.κ : ℝ) ≤ C
  signal : t.signal ≤ C*R
  total : Real.log S.d ≤ n*B*C*(t.m+t.r) + w*Real.log (D+1) + c
  price : b.total ≤ A + C*(1+t.h+t.m)*D

end Layout

namespace Experiments
variable {I H : Type*} {γ : Type} [Fintype γ] {u : Ultrafilter H}
    {G : Runs I u} (E : Experiments G γ) (A : ℕ → Pair γ) (M : ℕ → Mesh)
    (c : E.Bounds A M) {l : Filter I}

local notation "T" => E.tests A M c

theorem growth_of_controlled
    (h : MatrixRun.Controlled (E.row A M c) (fun i _ => E.R i) l u G.t G.copies G.B) :
    Experiment.Growth T l u G.copies (fun b => G.B b) :=
  MatrixRun.growth G.run (E.row A M c) G.hn _ (fun i _ => E.pos i) h

/-- Enlarge the constant once for each fixed query. Only the offsets
and the inner threshold may depend on the replica. -/
theorem growth
    (h : ∀ j, ∃ C ≥ (1:ℝ), ∀ᶠ i in l, ∀ n, ∃ a w z : ℝ, 0 ≤ w ∧
      ∀ᶠ b in (u : Filter H), ∃ D, (E.S i n b).Costs (queries A M j) (c i j n b)
        (G.t i) (G.copies n) (G.B b) C a w z (E.R i) D) :
    Experiment.Growth T l u G.copies (fun b => G.B b) := by
  intro j
  obtain ⟨C,hC,hi⟩ := h j
  let Q := queries A M j
  let C' := max C (Real.log Q.q + C*Real.log Q.l)
  have hle : C ≤ C' := le_max_left ..
  have hf : Real.log Q.q + C*Real.log Q.l ≤ C' := le_max_right ..
  have hl := Real.log_natCast_nonneg Q.l
  refine ⟨C',hC.trans hle,hi.mono fun i hh n => ?_⟩
  obtain ⟨a,w,z,hw,hb⟩ := hh n
  refine ⟨a,w,z,hw,hb.mono fun b hd => ?_⟩
  obtain ⟨D,hD⟩ := hd
  have ht := add_nonneg (G.t i).m_pos (G.t i).r_pos.le
  have hp := mul_nonneg (G.hn n).le (Nat.cast_nonneg (G.B b) : (0:ℝ) ≤ G.B b)
  refine ⟨D,hD.mode,hD.cut,(G.run i b).test_temperature _ (G.hn n) _ (E.pos i),?_,?_,?_,?_,?_⟩
  · exact (add_le_add_right (mul_le_mul_of_nonneg_right hD.sites hl) _).trans hf
  · exact (le_add_of_nonneg_right (mul_nonneg (zero_le_one.trans hC) hl)).trans hf
  · exact hD.signal.trans (mul_le_mul_of_nonneg_right hle (E.pos i).le)
  · exact hD.total.trans (add_le_add_left (add_le_add_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hp) ht) _) _)
  · refine ((G.run i b).test_budget (E.row A M c i j n b) (G.hn n) _ (E.pos i)).le.trans ?_
    change (c i j n b).total ≤ _
    exact hD.price.trans (add_le_add_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (G.t i).size_pos.le) hD.mode) _)

end Experiments
end
end ZilberPink.Spectrum.Presentation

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
    (a : Query γ) {S : Finset L} {b : FinitePlace L → ℝ} {E C₀ H : ℝ}
    {Q K m : ℕ} {k : γ → ℕ}
    (h : ∀ j, PlaceBounds S b E C₀ H Q (k j) d (m*d) (V j)) (hk : ∀ j, k j ≤ K)
    (hQ : 0 < Q) (hE : 0 ≤ E) (hb : ∀ v, 1 ≤ b v) (hs : Function.HasFiniteMulSupport b)

local notation "U" => queryLayout D t s N d c slot σ y V hV
local notation "β" => queryBudget D t s N d c slot σ y V hV a h hk hQ hE hb hs

/-- A single catalogue of operators supplies all scalar tests. Only the
offset depends on the scalar minor. The site bound absorbs the mode cost. -/
theorem query_costs (u : Scale) {n B : ℕ} (hN : N = n*B) {C A R : ℝ}
    (hcut : temperature n B * d ≤ 2*u.eta*Real.sqrt u.r)
    (hc : (((c+1)*8+1 : ℕ) : ℝ) ≤ C) (hr : u.signal ≤ C*R)
    (htot : (Fintype.card (Wire D) * ((t+s)+(c+1)*(t+8*s)) : ℕ)*Real.log 2 ≤ C*(u.m+u.r))
    (hoff : Rows.meanOffset a.a a.pivot K E b ≤ A) (ha : slope S Q K m ≤ C*(1+u.h+u.m)) :
    (U).Costs a β u n B C A C (C*Real.log 2) R d := by
  have hd : 0 < d := NeZero.pos d
  have hslots : ((c+1:ℕ) : ℝ) ≤ C :=
    (Nat.cast_le.mpr (show c+1 ≤ (c+1)*8+1 by omega)).trans hc
  have hm : (c+1:ℕ)*Real.log (2*(d:ℝ)) ≤ C*Real.log ((d:ℝ)+1) + C*Real.log 2 := by
    rw [Real.log_mul (by norm_num) (by positivity),mul_add,add_comm]
    exact add_le_add (mul_le_mul hslots
      (Real.log_le_log (by positivity) (le_add_of_nonneg_right zero_le_one))
      (Real.log_natCast_nonneg d) ((Nat.cast_nonneg _).trans hslots))
      (mul_le_mul_of_nonneg_right hslots (by positivity))
  refine ⟨Nat.cast_nonneg _,hcut,?_,hr,?_,?_⟩
  · change (Fintype.card (Option (Channel c)) : ℝ) ≤ C
    rwa [Fintype.card_option,channel_card]
  · change Real.log (Fintype.card (Index D t s N d c) : ℝ) ≤ _
    rw [index_log D t s N d c hd,hN]
    have hrep := mul_le_mul_of_nonneg_left htot (show 0 ≤ (n:ℝ)*B by positivity)
    simp only [Nat.cast_mul] at hrep ⊢
    linarith only [hm,hrep]
  · change ((U).test a β R).bounds.total ≤ _
    rw [query_test,scored_budget]
    exact add_le_add hoff (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg _))

end
end ZilberPink.CauchyGate.WireProgram.Cloud
