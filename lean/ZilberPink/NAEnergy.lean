import ZilberPink.NAPencil
import ZilberPink.FAContinuous

/-!
# Linear and quadratic terms for the weighted projections

A real vector uses the same system of normalized sections
for both cuts in each pair. The quadratic term depends on
the relative phase of the conjugate section.
-/

namespace ZilberPink.Coordinates.FixedPart.Pencil

open Matrix SplitAnalytic FiniteMonodromy Filter
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} (D : Pencil w a)
    {Q : Matrix (Fin r) (Fin r) ℚ} {B C : Mat r} {v : Vec r}

noncomputable def linearTerm (Q : Matrix (Fin r) (Fin r) ℚ) (v : Vec r) (g : ℤ → Vec r) : ℂ :=
  ∑ p ∈ D.edges, (D.coeff p : ℂ) * cross w p Q v (g p)

noncomputable def quadTerm (Q : Matrix (Fin r) (Fin r) ℚ) (B : Mat r) (g : ℤ → Vec r) (c : ℂ) : ℝ :=
  ∑ p ∈ D.edges, D.coeff p *
    (energy w p Q ((projector a B p).mulVec (g p + c • star (g (w + 1 - p)))) - energy w p Q (g p))

theorem quadTerm_eq (hB : Polarized w a Q B) {g : ℤ → Vec r}
    (hg : ∀ p ∈ D.edges, g p ∈ piece a B (p - 1)) {c : ℂ} (hc : ‖c‖ = 1) :
    D.quadTerm Q B g c = ∑ p ∈ D.edges, D.coeff p *
      (energy w p Q (star (g (w + 1 - p))) - energy w p Q (g p)) := by
  unfold quadTerm
  apply Finset.sum_congr rfl
  intro p hp
  have hu := hg p hp
  have hv : star (g (w + 1 - p)) ∈ piece a B p := by
    simpa only [show w - (w + 1 - p - 1) = p by omega] using hB.realForm _ _ (hg _ (D.flip p hp))
  rw [mulVec_add, mulVec_smul, project_piece hB.basis hu, project_piece hB.basis hv,
    above, if_neg (by omega : ¬ p ≤ p - 1), above, if_pos le_rfl, zero_smul, one_smul, zero_add,
    energy_smul, hc, one_pow, one_mul]

theorem total_change (hB : Polarized w a Q B) (hC : Polarized w a Q C) (hv : star v = v)
    {f g : ℤ → Vec r} (hf : ∀ p ∈ D.edges, f p ∈ step a C p ∧
      f p - (projector a B p).mulVec v ∈ columnSpace B {i | a i < p})
    {z c : ℂ} (hz : z * c = star z)
    (hg : ∀ p ∈ D.edges, f p - (projector a B p).mulVec v = z • g p) :
    D.total Q C v - D.total Q B v = (z * D.linearTerm Q v g).re + ‖z‖ ^ 2 * D.quadTerm Q C g c := by
  unfold total linearTerm quadTerm
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have h := energy_change hB hC v (hf p hp).1 (hf _ (D.flip p hp)).1 (hf p hp).2
  dsimp only at h
  rw [hv, hg p hp, hg _ (D.flip p hp), star_smul, ← hz, ← smul_smul, ← smul_add,
    mulVec_smul, energy_smul, energy_smul, map_smul, smul_eq_mul] at h
  rw [← mul_sub, h, mul_left_comm z]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem analyticAt_linearTerm {g : ℤ → ℂ → Vec r} (hg : ∀ p ∈ D.edges, AnalyticAt ℂ (g p) 0) :
    AnalyticAt ℂ (fun z => D.linearTerm Q v (fun p => g p z)) 0 := by
  unfold linearTerm
  apply Finset.analyticAt_fun_sum
  intro p hp
  exact analyticAt_const.fun_mul (((cross w p Q v).toContinuousLinearMap.analyticAt _).comp (hg p hp))

theorem continuousAt_total {T : Type*} [TopologicalSpace T] {t : T} {H : T → Mat r}
    (hH : ∀ p ∈ D.edges, ContinuousAt (fun z => projector a (H z) p) t) :
    ContinuousAt (fun z => D.total Q (H z) v) t := by
  unfold total
  apply tendsto_finsetSum
  intro p hp
  exact continuousAt_const.mul (continuous_energy.continuousAt.comp
    (continuousAt_mulVec (v := fun _ => v) (hH p hp) continuousAt_const))

theorem continuousAt_quadTerm {H : ℂ → Mat r} {g : ℤ → ℂ → Vec r}
    (hH : ∀ p ∈ D.edges, ContinuousAt (fun z => projector a (H z) p) 0)
    (hg : ∀ p ∈ D.edges, AnalyticAt ℂ (g p) 0) (c : ℂ) :
    ContinuousAt (fun b : ℂ × ℂ => D.quadTerm Q (H b.1) (fun p => g p b.1) b.2) (0, c) := by
  unfold quadTerm
  apply tendsto_finsetSum
  intro p hp
  have hP : ContinuousAt (fun t : ℂ × ℂ => projector a (H t.1) p) (0, c) :=
    (hH p hp).comp_of_eq continuousAt_fst rfl
  have hs : ContinuousAt (fun t : ℂ × ℂ => g p t.1) (0, c) :=
    (hg p hp).continuousAt.comp_of_eq continuousAt_fst rfl
  have hk : ContinuousAt (fun t : ℂ × ℂ => g (w + 1 - p) t.1) (0, c) :=
    (hg _ (D.flip p hp)).continuousAt.comp_of_eq continuousAt_fst rfl
  have hd := continuousAt_mulVec hP (hs.add (continuousAt_snd.smul hk.star))
  have hm : Continuous (energy w p Q) := continuous_energy
  exact continuousAt_const.mul ((hm.continuousAt.comp hd).sub (hm.continuousAt.comp hs))

end ZilberPink.Coordinates.FixedPart.Pencil
