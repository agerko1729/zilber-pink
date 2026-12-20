import ZilberPink.ConjugateClosureFinite
import ZilberPink.ConjugateClosureTensor
import ZilberPink.EulerSum
import ZilberPink.MXBlock

/-!
# Logarithmic arithmetic connections on direct sums
-/

namespace ZilberPink.Fuchsian

open Matrix Filter Coordinates AffineLine HodgeSum
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r s : ℕ} {P : Finset ℂ} {p : ℂ} {A : ℂ → Mat r} {B : ℂ → Mat s}

private def blocks (r s : ℕ) : Mat r × Mat s →L[ℂ] Mat (r+s) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => block u.1 u.2
      map_add' := by
        intro u v
        ext i j
        induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp
      map_smul' := by
        intro c u
        ext i j
        induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp }

private theorem mero_entry (h : MeromorphicAt A p) (i j) : MeromorphicAt (fun t => A t i j) p := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,LogDegree.analytic_entry hn i j⟩

private theorem mero_block (h : MeromorphicAt A p) (k : MeromorphicAt B p) :
    MeromorphicAt (fun t => block (A t) (B t)) p := by
  apply PlaneVariation.meromorphic_entries
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;> simp only [block_ll,block_lr,block_rl,block_rr]
  · exact mero_entry h _ _
  · exact analyticAt_const.meromorphicAt
  · exact analyticAt_const.meromorphicAt
  · exact mero_entry k _ _

theorem LogFrameAt.directSum (h : LogFrameAt A p) (k : LogFrameAt B p) :
    LogFrameAt (fun t => block (A t) (B t)) p := by
  obtain ⟨C,T,J,hc,hd,he⟩ := h
  obtain ⟨D,U,K,hf,hg,hi⟩ := k
  have hv : MeromorphicAt (fun t => (block (C t) (D t))⁻¹) p := by
    exact (mero_block hd hg).congr ((he.and hi).mono fun t ht => (block_inv ht.1.1 ht.2.1).symm)
  obtain ⟨L,hL,hL'⟩ := (blocks r s).bound
  refine ⟨fun t => block (C t) (D t),fun t => block (T t) (U t),L * max J K,mero_block hc hf,hv,?_⟩
  filter_upwards [he,hi] with t ht hu
  refine ⟨by rw [block_det];exact mul_ne_zero ht.1 hu.1,?_,?_⟩
  · rw [block_mul,block_mul,block_sub]
    exact (blocks r s).hasFDerivAt.comp_hasDerivAt t (ht.2.1.prodMk hu.2.1)
  calc
    _ ≤ ‖t-p‖ * (L * ‖(T t,U t)‖) := mul_le_mul_of_nonneg_left (hL' (T t,U t)) (norm_nonneg _)
    _ = L * (‖t-p‖ * max ‖T t‖ ‖U t‖) := mul_left_comm _ _ _
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ hL.le
      rcases le_total ‖T t‖ ‖U t‖ with hl|hl
      · rw [max_eq_right hl]
        exact hu.2.2.trans (le_max_right _ _)
      · rw [max_eq_left hl]
        exact ht.2.2.trans (le_max_left _ _)

theorem LogarithmicEnds.directSum (h : LogarithmicEnds P A) (k : LogarithmicEnds P B) :
    LogarithmicEnds P (fun t => block (A t) (B t)) := by
  have he : atInfinity (fun t => block (A t) (B t)) = fun t => block (atInfinity A t) (atInfinity B t) :=
    funext fun t => ((blocks r s).map_smul _ (A t⁻¹,B t⁻¹)).symm
  exact ⟨fun t ht => (h.finite t ht).directSum (k.finite t ht),he.symm ▸ h.infinite.directSum k.infinite⟩

variable (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
include hp

theorem ArithmeticConnection.directSum {V : Variation (model P) r} {W : Variation (model P) s}
    (h : ArithmeticConnection V) (k : ArithmeticConnection W) (hw : V.weight = W.weight) :
    ArithmeticConnection (V.directSum W hw) := by
  obtain ⟨A,ha,hb,⟨C⟩⟩ := h
  obtain ⟨B,hc,hd,⟨D⟩⟩ := k
  let R := C.directSum D hw
  have he := hb.directSum hd
  refine ⟨_,(R.regular_of_logarithmicEnds he).arithmetic hp ?_,he,⟨R⟩⟩
  intro σ t ht
  change block (A (σ t)) (B (σ t)) = (block (A t) (B t)).map σ.toRingHom
  rw [block_map,ha.equivariant hp σ t ht,hc.equivariant hp σ t ht]
  rfl

theorem ArithmeticConnection.sum {w : ℤ} (L : List (WeightedVariation (model P) w))
    (h : ∀ W ∈ L, ArithmeticConnection W.V) : ArithmeticConnection (WeightedVariation.sum L).V := by
  induction L with
  | nil => exact .of_rank_le_two hp _ (Nat.zero_le _)
  | cons W L ih =>
    exact (h W (List.mem_cons_self ..)).directSum hp (ih fun U hu => h U (List.mem_cons_of_mem _ hu))
      (W.weight.trans (WeightedVariation.sum L).weight.symm)

end
end ZilberPink.Fuchsian
