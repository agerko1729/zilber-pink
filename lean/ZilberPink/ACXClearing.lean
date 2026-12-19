import ZilberPink.ACXGrowth
import Mathlib.Analysis.Analytic.Constructions

/-!
# Clearing the poles of a vector of functions

Only power bounds at the deleted points and at infinity
are needed. A common denominator clears every component.
-/

namespace ZilberPink.Fuchsian

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] {f : ℂ → E} {P : Finset ℂ}

def PowerBoundAt (f : ℂ → E) (p : ℂ) : Prop :=
  ∃ N : ℕ, ∃ C : ℝ, ∀ᶠ z in 𝓝[≠] p, ‖z-p‖ ^ N * ‖f z‖ ≤ C

def PowerBoundInfinity (f : ℂ → E) : Prop :=
  ∃ N : ℕ, ∃ C R : ℝ, 0 ≤ C ∧ ∀ z, R ≤ ‖z‖ → ‖f z‖ ≤ C * ‖z‖ ^ N

noncomputable def poles (P : Finset ℂ) (z : ℂ) : ℂ := ∏ p ∈ P, (z-p)

theorem poles_ne_zero (P : Finset ℂ) (z : ℂ) : poles P z ≠ 0 ↔ z ∉ P := by
  simp [poles,Finset.prod_eq_zero_iff,sub_eq_zero]

theorem analyticAt_poles (P : Finset ℂ) (z : ℂ) : AnalyticAt ℂ (poles P) z :=
  P.analyticAt_fun_prod fun _ _ => analyticAt_id.sub analyticAt_const

private theorem norm_poles (P : Finset ℂ) (z : ℂ) :
    ‖poles P z‖ ≤ (∏ p ∈ P, (1+‖p‖)) * (1+‖z‖)^P.card := by
  unfold poles
  rw [norm_prod,← Finset.prod_const,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
  intro p _
  exact (norm_sub_le z p).trans (by nlinarith [norm_nonneg z,norm_nonneg p])

private theorem near_poles (ha : ∀ z ∉ P, ContinuousAt f z) (hl : ∀ z ∈ P, PowerBoundAt f z) :
    ∃ N : ℕ, ∀ p : ℂ, ∃ C : ℝ, ∀ᶠ z in 𝓝 p, z ∉ P → ‖poles P z‖ ^ N * ‖f z‖ ≤ C := by
  classical
  choose n c hc using (show ∀ p : P, PowerBoundAt f p from fun p => hl p.val p.property)
  let N := Finset.univ.sup n
  refine ⟨N,fun p => ?_⟩
  by_cases hp : p ∈ P
  · let i : P := ⟨p,hp⟩
    have hi : n i ≤ N := Finset.le_sup (Finset.mem_univ i)
    let g := fun z => ‖poles (P.erase p) z‖ ^ N * ‖z-p‖ ^ (N - n i)
    have hg : ContinuousAt g p :=
      ((analyticAt_poles _ p).continuousAt.norm.pow N).mul ((continuousAt_id.sub continuousAt_const).norm.pow _)
    refine ⟨(g p + 1) * |c i|,?_⟩
    filter_upwards [eventually_nhdsWithin_iff.mp (hc i),hg.eventually_lt_const (lt_add_one _)] with z hz h₁ hz'
    have h₂ : ‖z-p‖ ^ n i * ‖f z‖ ≤ |c i| :=
      (hz (show z ≠ p from fun he => hz' (he.symm ▸ hp))).trans (le_abs_self _)
    have he : poles P z = poles (P.erase p) z * (z-p) :=
      (Finset.prod_erase_mul _ _ hp).symm
    calc
      _ = g z * (‖z-p‖ ^ n i * ‖f z‖) := by
        rw [he,norm_mul,mul_pow]
        dsimp only [g]
        rw [← mul_assoc, mul_assoc _ (‖z-p‖ ^ (N - n i)), ← pow_add, Nat.sub_add_cancel hi]
      _ ≤ _ := mul_le_mul h₁.le h₂ (by positivity) (by dsimp [g]; positivity)
  let g := fun z => ‖poles P z‖ ^ N * ‖f z‖
  have hg : ContinuousAt g p := ((analyticAt_poles P p).continuousAt.norm.pow N).mul (ha p hp).norm
  exact ⟨g p + 1, (hg.eventually_lt_const (lt_add_one _)).mono (fun _ h _ => h.le)⟩

theorem cleared_bound (ha : ∀ z ∉ P, ContinuousAt f z)
    (hl : ∀ z ∈ P, PowerBoundAt f z) (hi : PowerBoundInfinity f) :
    ∃ N M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∉ P, ‖poles P z‖ ^ N * ‖f z‖ ≤ C * (1+‖z‖) ^ M := by
  classical
  obtain ⟨N,hN⟩ := near_poles ha hl
  choose b hb using hN
  obtain ⟨k,A,R,hA,hR⟩ := hi
  let V := fun p => {z | z ∉ P → ‖poles P z‖ ^ N * ‖f z‖ ≤ b p}
  obtain ⟨F,_,hF⟩ := (isCompact_closedBall (0:ℂ) R).elim_nhds_subcover V (fun p _ => hb p)
  obtain ⟨B,hB⟩ := (F.finite_toSet.image b).bddAbove
  let L := (∏ p ∈ P, (1+‖p‖)) ^ N * A
  let C := max L |B|
  have hC : 0 ≤ C := (abs_nonneg B).trans (le_max_right _ _)
  refine ⟨N,P.card * N + k,C,hC,fun z hz => ?_⟩
  have h₁ : 1 ≤ 1+‖z‖ := le_add_of_nonneg_right (norm_nonneg _)
  rcases le_total ‖z‖ R with h | h
  · obtain ⟨p,hp,hz'⟩ := mem_iUnion₂.mp (hF (mem_closedBall_zero_iff.mpr h))
    have he := (hz' hz).trans (hB ⟨p,hp,rfl⟩)
    exact (he.trans ((le_abs_self B).trans (le_max_right L _))).trans
      (le_mul_of_one_le_right hC (one_le_pow₀ h₁))
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_poles P z) N
  have h₃ : ‖f z‖ ≤ A * (1+‖z‖)^k := (hR z h).trans (by gcongr; linarith)
  calc
    _ ≤ ((∏ p ∈ P, (1+‖p‖)) * (1+‖z‖)^P.card)^N * (A * (1+‖z‖)^k) :=
      mul_le_mul h₂ h₃ (norm_nonneg _) (by positivity)
    _ = L * (1+‖z‖)^(P.card * N + k) := by rw [mul_pow,pow_add,pow_mul]; unfold L; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

end ZilberPink.Fuchsian
