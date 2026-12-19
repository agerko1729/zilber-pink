import ZilberPink.GramRadiusWeight

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix Energy.Hermitian GramVolume GramLeak
open scoped ComplexOrder MatrixOrder
variable {r : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : ι → Mat r) (x : ι) (c : ℝ)

private def contractible (S : Finset ι) : Prop := ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) →
  logdet (M x + ∑ i ∈ S, a i • M i) ≤
    logdet ((1+∑ i ∈ S, a i) • M x) + S.card * c

omit [Fintype ι] in
private theorem add_vertex (hm : ∀ i, (M i).PosDef) (hc : 0 ≤ c)
    {S : Finset ι} (hS : contractible M x c S) {y z : ι} (hy : y ∈ S) (hz : z ∉ S)
    (he : ∀ B : Mat r, B.PosSemidef → logdet (M z+B)-logdet (M y+B) ≤ c) :
    contractible M x c (insert z S) := by
  intro a ha
  let b := fun i => a i + if i = y then a z else 0
  have hb (i : ι) : 0 ≤ b i := add_nonneg (ha i) (by split <;> simp only [ha,le_refl])
  let A := M x + ∑ i ∈ S, a i • M i
  have hA : A.PosSemidef := by
    apply Matrix.nonneg_iff_posSemidef.mp
    exact add_nonneg (hm x).posSemidef.nonneg (Finset.sum_nonneg fun i _ => ((hm i).posSemidef.smul (ha i)).nonneg)
  have h₁ : M x + ∑ i ∈ S, b i • M i = a z • M y + A := by
    simp only [b,add_smul,ite_smul,zero_smul,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos hy]
    unfold A
    abel
  have h₂ : ∑ i ∈ S, b i = ∑ i ∈ insert z S, a i := by
    simp only [b,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos hy,Finset.sum_insert hz,add_comm]
  have hk := hS b hb
  rw [h₁,h₂] at hk
  have hj := weighted_test (hm z) (hm y) hc he (ha z) hA
  have ht : M x + ∑ i ∈ insert z S, a i • M i = a z • M z + A := by
    rw [Finset.sum_insert hz]
    unfold A
    abel
  rw [ht,Finset.card_insert_of_notMem hz,Nat.cast_succ]
  linarith only [hk,hj]

/-- In a connected finite graph of positive matrices, each edge of
a spanning tree costs at most one copy of the worst test error. -/
theorem sum_bound (hm : ∀ i, (M i).PosDef) (hc : 0 ≤ c)
    (hedge : ∀ S : Finset ι, x ∈ S → S ≠ Finset.univ → ∃ y ∈ S, ∃ z ∉ S,
      ∀ B : Mat r, B.PosSemidef → logdet (M z+B)-logdet (M y+B) ≤ c) :
    logdet (M x + ∑ i, M i) - logdet (M x) ≤ r*Real.log (1+Fintype.card ι)/2 + Fintype.card ι*c := by
  classical
  let U := {S : Finset ι | x ∈ S ∧ contractible M x c S}
  have hu : U.Nonempty := by
    refine ⟨{x},by simp,fun a _ => ?_⟩
    simp only [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,one_mul,add_smul,one_smul]
    exact le_add_of_nonneg_right hc
  obtain ⟨S,⟨hx,hS⟩,hmax⟩ := U.toFinite.exists_maximal hu
  have heq : S = Finset.univ := by
    by_contra hn
    obtain ⟨y,hy,z,hz,h⟩ := hedge S hx hn
    have ha : insert z S ∈ U := ⟨Finset.mem_insert_of_mem hx,add_vertex M x c hm hc hS hy hz h⟩
    exact hz (hmax ha (Finset.subset_insert _ _) (Finset.mem_insert_self ..))
  have h := hS (fun _ => 1) (fun _ => zero_le_one)
  simp only [heq,one_smul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one] at h
  rw [logdet_smul (hm x) (by positivity)] at h
  linarith only [h]

end
end ZilberPink.GramRadius
