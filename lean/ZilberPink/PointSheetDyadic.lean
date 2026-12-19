import ZilberPink.FineSample

/-!
# Algebraic approximation throughout a fine sheet

Rounding the independent coordinates also works at displaced
points. The Lipschitz estimate controls the resulting error
in all coordinates of the original system.
-/

namespace ZilberPink.Precision.Locus

open Filter Metric Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)


theorem ArithmeticCost.mono {y : Vec n} {d h d' h' : ℕ}
    (hc : ArithmeticCost y d h) (hd : d ≤ d') (hh : h ≤ h') :
    ArithmeticCost y d' h' := by
  obtain ⟨J,fJ,hJ,hm,hr,h⟩ := hc
  exact ⟨J,fJ,hJ,hm,hr.trans hd,fun E fE hE v hv i => (@h E fE hE v hv i).mono hh⟩

namespace MaximalSystem.FineSheet

variable {N} {a : ℕ} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ} (F : N.FineSheet a j R)

include F in

theorem approximate {m b : ℕ} {y : Vec n} (hy : dist y (x a) < R/2)
    (heq : ∀ i ∈ N.s, eval y (N.p a i) = 0) (h₀ : 2/(2:ℝ)^m < R/2)
    (hx : ∀ i, ‖y (j i)‖ + 1 ≤ (2:ℝ)^m) (h : N.RelativeLift a j R b) :
    ∃ w ∈ PrimeChart.locus (N.prime a), dist w y ≤ 2*n*(2/(2:ℝ)^m) ∧
      ArithmeticCost w (Module.finrank ℚ Gaussian.field * b) (b*(3*m+2)) := by
  let t := fun i => Gaussian.approx m (y (j i))
  have hr := F.pos
  have hty : dist t (y ∘ j) ≤ 2/(2:ℝ)^m := by
    rw [dist_comm,dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun i => Gaussian.approx_error m (y (j i)))
  have hyx : dist (y ∘ j) (x a ∘ j) < R/2 := by
    apply lt_of_le_of_lt _ hy
    rw [dist_eq_norm,dist_eq_norm]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun i => norm_le_pi_norm (y-x a) (j i))
  have ht : t ∈ ball (x a ∘ j) R := (dist_triangle t (y ∘ j) _).trans_lt (by linarith)
  have hy' : y ∈ ball (x a) (32*((1+dimension N.s)*R)) := by
    rw [mem_ball]
    nlinarith [Nat.cast_nonneg (α := ℝ) (dimension N.s)]
  have hd : dimension N.s ≤ n := by simpa using Fintype.card_le_of_injective j j.injective
  have hdist : dist (F.lift t) y ≤ 2*n*(2/(2:ℝ)^m) := by
    rw [← F.recovers y hy' heq]
    exact (F.lipschitz _ ht _ (hyx.trans (by linarith))).trans
      (mul_le_mul (by exact_mod_cast Nat.mul_le_mul_left 2 hd) hty dist_nonneg (by positivity))
  have he := F.projects _ ht
  have hc (i) : Clear Gaussian.field (2^m) (m+1) (F.lift t (j i)) := by
    rw [show F.lift t (j i) = t i from congrFun he i]
    exact Gaussian.approx_clear _ _ (hx i)
  have hm (i) : F.lift t (j i) ∈ Gaussian.field := by
    obtain ⟨w,hw,_⟩ := hc i
    exact hw ▸ w.property
  obtain ⟨J,fJ,hJ,hp,hr,hh⟩ := h Gaussian.field (F.lift t) (F.mem_locus ht) (he.symm ▸ ht) hm
  refine ⟨F.lift t,F.mem_locus ht,hdist,J,fJ,hJ,hp,hr,fun E fE hE v hv i => ?_⟩
  letI := fE
  have hH (k) : HeightLE (v (j k)) (m + (m+1) + m) := by
    have he : Clear E (2^m) (m+1) (v (j k):ℂ) := by
      change Clear E _ _ ((algebraMap E ℂ ∘ v) (j k))
      rw [hv]
      exact (hc k).of_le (hJ.trans hE)
    exact he.height (by positivity) le_rfl
  exact (hh E hE v hv _ hH i).mono (Nat.mul_le_mul_left b (by omega))

end MaximalSystem.FineSheet
end
end ZilberPink.Precision.Locus
