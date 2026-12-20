import ZilberPink.AffinePrincipalModel
import ZilberPink.AffineLine

/-!
# The principal open for a line with finitely many parameters removed
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffineLine.PolynomialOpen

open MvPolynomial
variable (P : Finset ℂ)

def cut : PrimeChart.Pol 1 := ∏ a ∈ P, (X 0 - C a)

theorem valid (v : Vec 1) : eval v (cut P) ≠ 0 ↔ v 0 ∉ P := by
  simp only [cut,map_prod,map_sub,eval_X,eval_C,Finset.prod_ne_zero_iff,sub_ne_zero]
  exact ⟨fun h hh => h _ hh rfl,fun h a ha he => h (he.symm ▸ ha)⟩

theorem cut_ne : cut P ≠ 0 := by
  obtain ⟨x,hx⟩ := P.finite_toSet.exists_notMem
  intro h
  exact (valid P (fun _ => x)).mpr hx (by rw [h,map_zero])

abbrev obj := AffinePrincipal.obj (cut P) (cut_ne P)

def toLine (b : (obj P).X) : Space P :=
  of ((AffinePrincipal.back _ b).val 0) ((valid P _).mp (AffinePrincipal.back _ b).property)

theorem surjective : Surjective (toLine P) := by
  intro u
  let t : AffinePrincipal.region (cut P) := ⟨fun _ => coord u,(valid P _).mpr (coord_notMem u)⟩
  refine ⟨AffinePrincipal.into _ t,coord_injective ?_⟩
  change (AffinePrincipal.back (cut P) (AffinePrincipal.into _ t)).val 0 = _
  rw [AffinePrincipal.back_into]

theorem regular : (obj P).M.RegularInCharts (model P) (toLine P) := by
  change (AffinePrincipal.model (cut P)).RegularInCharts (model P) (toLine P)
  intro x
  refine ⟨univ,0,0,![1,X 1],fun _ => 1,isOpen_univ,mem_univ _,
    fun z _ => ⟨AffinePrincipal.nonzero _ z,one_ne_zero,?_⟩⟩
  change ∀ m : Fin 2, _
  intro m
  change MvPolynomial.eval _ 1 ≠ 0 ∧ (model P).chart 0 (toLine P z) m = _
  rw [chart_zero]
  fin_cases m
  · simp
  · change eval ((AffinePrincipal.model (cut P)).chart 0 z) 1 ≠ 0 ∧
      (AffinePrincipal.model (cut P)).chart 0 z 1 = MvPolynomial.eval _ (X _) / MvPolynomial.eval _ 1
    simp

end AffineLine.PolynomialOpen

end
end ZilberPink.Coordinates
