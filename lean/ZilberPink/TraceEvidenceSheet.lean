import ZilberPink.TraceEvidenceMoments

/-!
# Approximate period equations with an arbitrary finite number of sheets

Only one signed first moment per edge is needed. The permutations
need not satisfy any relations in the fundamental group.
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

namespace Net

variable {x : punctured P} (N : Net P A x)

structure Samples where
  m : ℕ
  pos : 0 < m
  value : N.Vertex → Fin m → Mat r
  perm : N.Edge → Equiv.Perm (Fin m)

namespace Samples
variable {N} (T : N.Samples)

def average (v : N.Vertex) := (T.m : ℂ)⁻¹ • ∑ i, T.value v i

def mismatch (B : ℂ → Mat r) (e : N.Edge) (i : Fin T.m) :=
  N.entry e (N.target e) (T.value (N.target e) (T.perm e i)) -
    N.entry e (N.source e) (T.value (N.source e) i) - N.moments B e

def bias (B : ℂ → Mat r) (e : N.Edge) := (T.m : ℂ)⁻¹ • ∑ i, T.mismatch B e i

theorem bias_eq (B : ℂ → Mat r) (e : N.Edge) :
    T.bias B e = N.boundary T.average e - N.moments B e := by
  change _ = N.entry e (N.target e) (T.average (N.target e)) -
    N.entry e (N.source e) (T.average (N.source e)) - _
  have hm : (T.m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr T.pos.ne'
  simp only [bias,mismatch,Finset.sum_sub_distrib,← map_sum,Equiv.sum_comp (T.perm e),
    Finset.sum_const,Finset.card_fin,← Nat.cast_smul_eq_nsmul ℂ,smul_sub,inv_smul_smul₀ hm,average,map_smul]

theorem bias_le (B : ℂ → Mat r) (e : N.Edge) :
    ‖T.bias B e‖ ≤ (T.m : ℝ)⁻¹ * ∑ i, ‖T.mismatch B e i‖ := by
  rw [bias,norm_smul,norm_inv,Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)

end Samples

def Approximates (B : ℂ → Mat r) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ T : N.Samples, ∀ e, ‖T.bias B e‖ < ε

theorem approximates_iff : N.Approximates B ↔ N.moments B ∈ N.boundary.range := by
  classical
  letI : Fintype N.Edge := Fintype.ofFinite _
  constructor
  · intro h
    have hh : N.moments B ∈ closure (N.boundary.range : Set (N.Edge → Mat r)) := by
      apply Metric.mem_closure_iff.mpr
      intro ε he
      obtain ⟨T,ht⟩ := h ε he
      refine ⟨N.boundary T.average,⟨_,rfl⟩,(dist_pi_lt_iff he).mpr fun e => ?_⟩
      rw [dist_comm,dist_eq_norm,← T.bias_eq]
      exact ht e
    exact N.boundary.range.closed_of_finiteDimensional.closure_subset hh
  rintro ⟨v,hv⟩ ε he
  let T : N.Samples := ⟨1,by decide,fun w _ => v w,fun _ => Equiv.refl _⟩
  have ht : T.average = v := by ext w; simp [Samples.average,T]
  exact ⟨T,fun e => by rw [T.bias_eq,ht,hv,sub_self,norm_zero];exact he⟩

theorem solution_iff_approximates (ha : AnalyticOnNhd ℂ A (punctured P)) (hb : AnalyticOnNhd ℂ B (punctured P)) :
    (∃ F, Solution P A B F) ↔ N.Approximates B :=
  (N.solution_iff_moments ha hb).trans N.approximates_iff.symm

end Net
end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
