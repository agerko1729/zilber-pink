import ZilberPink.CycloComponents

/-!
# Avoiding the branch points by degree
-/

namespace ZilberPink.CycloSpecialization

open Polynomial
noncomputable section
open scoped NumberField

variable {E : CoeffField} {F : Polynomial (Polynomial E)}

def branchTest (F : Polynomial (Polynomial E)) := F.resultant F.derivative F.natDegree F.derivative.natDegree

theorem branchTest_ne_zero (hm : F.Monic) (hd : 0 < F.natDegree) (hi : Irreducible F) :
    branchTest F ≠ 0 := by
  intro he
  have h := dvd_of_resultant hm hi he
  have hn : F.derivative ≠ 0 := fun h => hd.ne' (natDegree_eq_zero_of_derivative_eq_zero h)
  exact (natDegree_derivative_lt hd.ne').not_ge (natDegree_le_of_dvd h hn)

theorem separable_of_test (hm : F.Monic) {x : ℂ}
    (ht : (branchTest F).eval₂ (algebraMap E ℂ) x ≠ 0) : (atValue F x).Separable := by
  change IsCoprime _ _
  apply (isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro y
  simp only [aeval_def,Algebra.algebraMap_self,eval₂_id]
  by_contra! h
  have he : (atValue F.derivative x).eval y = 0 := by rw [atValue,← derivative_map]; exact h.2
  have hmon : (atValue F x).Monic := hm.map _
  have hd : (atValue F x).natDegree = F.natDegree := hm.natDegree_map _
  have hv := (common_root hmon.ne_zero (show (atValue F.derivative x).natDegree ≤ F.derivative.natDegree
    from natDegree_map_le)).mpr ⟨y,h.1,he⟩
  rw [hd,atValue,atValue,resultant_map_map] at hv
  exact ht hv

theorem coprime_of_degree {Q R : Polynomial E} (hq : Irreducible Q) (hr : R ≠ 0)
    (hd : R.natDegree < Q.natDegree) : IsCoprime Q R :=
  hq.coprime_iff_not_dvd.mpr (fun h => hd.not_ge (natDegree_le_of_dvd h hr))

theorem separable_of_degree (hm : F.Monic) (hd : 0 < F.natDegree) (hi : Irreducible F)
    {Q : Polynomial E} (hQ : Irreducible Q) (he : (branchTest F).natDegree < Q.natDegree)
    {x : ℂ} (hx : Q.eval₂ (algebraMap E ℂ) x = 0) : (atValue F x).Separable := by
  apply separable_of_test hm
  obtain ⟨p,q,h⟩ := coprime_of_degree hQ (branchTest_ne_zero hm hd hi) he
  intro ht
  have hv := congrArg (fun f : Polynomial E => f.eval₂ (algebraMap E ℂ) x) h
  simp [eval₂_add,eval₂_mul,hx,ht] at hv

end
end ZilberPink.CycloSpecialization
