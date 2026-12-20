import ZilberPink.ModularValuationRealize
import ZilberPink.ModularValuationRanks

/-! Infinitely many parameters retain all non-CM isogeny classes. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Set Function Filter
open scoped Topology
noncomputable section

open DisjointCusp
namespace ArrayData
variable {I : Type} [Fintype I] (E : ArrayData I)

def sample (n : ℕ) : ℂ := -((n * ∏ i, E.d i : ℕ) : ℂ)

theorem sample_injective : Injective E.sample := by
  have hk : 0 < ∏ i, E.d i := Finset.prod_pos fun i _ => E.hd i
  intro n m he
  exact mul_right_cancel₀ hk.ne' (Nat.cast_injective (neg_injective he))

theorem sample_ne_pole (n : ℕ) (i : I) : E.sample n ≠ E.pole i := by
  intro he
  have h := congrArg Complex.re he
  simp only [sample,pole,Complex.neg_re,Complex.natCast_re] at h
  have ha : 0 < (E.a i : ℝ) := Nat.cast_pos.mpr (E.ha i)
  exact ha.not_ge (h ▸ neg_nonpos.mpr (Nat.cast_nonneg _))

theorem free_sample (n : ℕ) {u : I → ℂ} (h : Follows E.pole E.shift u (E.sample n)) : Free u := by
  refine free_of_places (fun i => (h i).1) fun i => ?_
  obtain ⟨V,hc,_,ha⟩ := E.pattern.pairs i i
  have hd : (E.d i : ℂ) ∈ V.nonunits :=
    (inv_notMem_iff V (Nat.cast_ne_zero.mpr (E.hd i).ne')).mp ((hc i).mpr (Or.inl rfl))
  have hs : E.sample n ∈ V.nonunits := by
    obtain ⟨q,hq⟩ := Finset.dvd_prod_of_mem E.d (Finset.mem_univ i)
    have hf := V.nonunits.nsmul_mem hd (n*q)
    rw [nsmul_eq_mul,← Nat.cast_mul] at hf
    rw [sample,hq,mul_comm (E.d i),← mul_assoc]
    exact V.nonunits.neg_mem hf
  refine ⟨V,fun j => ?_⟩
  have hj : E.pole j ∉ V.nonunits := fun hv =>
    (inv_notMem_iff V (E.pole_ne_zero j)).mpr hv (ha j)
  have he : (E.sample n - E.pole j)⁻¹ ∈ V := by
    by_contra! hv
    have hu := (inv_notMem_iff V (sub_ne_zero.mpr (E.sample_ne_pole n j))).mp hv
    exact hj (by simpa using V.nonunits.sub_mem hs hu)
  rw [h.shifted V he,hc,or_self]
end ArrayData

end
end ZilberPink.Legendre.ModularValuation
