import ZilberPink.MixedCuspSum
import Mathlib.LinearAlgebra.DFinsupp

/-! # Independence of Deligne summands -/

namespace ZilberPink.MixedFiltrations

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] (D : MixedFiltrations K E)

theorem independent : iSupIndep D.cell := by
  classical
  rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
  intro s v hv hs i hi
  by_contra hn
  let A := s.filter fun j => v j ≠ 0
  obtain ⟨a,ha,hm⟩ := Finset.exists_max_image A Prod.fst ⟨i,Finset.mem_filter.mpr ⟨hi,hn⟩⟩
  let B := A.filter fun j => j.1 = a.1
  obtain ⟨b,hb,hl⟩ := Finset.exists_min_image B Prod.snd ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  obtain ⟨hb,he⟩ := Finset.mem_filter.mp hb
  obtain ⟨hb',hne⟩ := Finset.mem_filter.mp hb
  let U := D.front b.1 (b.2+1) ⊔ D.W (b.1-1)
  have hu : ∑ j ∈ s.erase b, v j ∈ U := by
    refine U.sum_mem fun j hj => ?_
    obtain ⟨hjb,hj⟩ := Finset.mem_erase.mp hj
    by_cases hz : v j = 0
    · rw [hz];exact U.zero_mem
    have ht : j ∈ A := Finset.mem_filter.mpr ⟨hj,hz⟩
    have hw := (hv j hj).1
    rcases (hm j ht).eq_or_lt with h | h
    · have hq := hl j (Finset.mem_filter.mpr ⟨ht,h⟩)
      have hp : j.2 ≠ b.2 := fun e => hjb (Prod.ext (h.trans he.symm) e)
      exact Submodule.mem_sup_left ⟨D.inc (by omega) hw.1,D.decF (by omega) hw.2⟩
    exact Submodule.mem_sup_right (D.inc (by omega) hw.1)
  have hh : v b = -(∑ j ∈ s.erase b, v j) := eq_neg_of_add_eq_zero_left ((Finset.add_sum_erase _ _ hb').trans hs)
  exact hne (D.piece_zero (hv b hb') (hh.symm ▸ U.neg_mem hu))

theorem complementary (A : Set (ℤ × ℤ)) : IsCompl (D.part A) (D.part Aᶜ) := by
  refine ⟨D.independent.disjoint_biSup_biSup disjoint_compl_right,?_⟩
  apply codisjoint_iff.mpr
  apply D.generated
  intro j p
  by_cases h : (j,p) ∈ A
  · exact (D.cell_le_part h).trans le_sup_left
  exact (D.cell_le_part (A := Aᶜ) h).trans le_sup_right

end ZilberPink.MixedFiltrations
