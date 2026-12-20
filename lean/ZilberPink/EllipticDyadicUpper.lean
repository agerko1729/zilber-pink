import ZilberPink.EllipticDyadicCover
import ZilberPink.EllipticDyadicPaired

/-! A nonconstant elliptic atlas on an arithmetic punctured line has finite dyadic character orbit. -/

namespace ZilberPink.EllipticDyadic

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Coordinates RiemannCover AffineLine Legendre ScottMotion.Restriction
variable {P : Finset ℂ} (U : UpperCharts (model P))

theorem upper (hp : ∀ z ∈ P, IsAlgebraic ℚ z) (hn : ¬ ∃ c, ∀ z, U.jValue z = c) :
    ∃ x : punctured P, IsAlgebraic ℚ x.val ∧ Stable (character U.variation x) := by
  obtain ⟨D,hD⟩ := exists_chart U hp hn
  obtain ⟨E,hE⟩ := legendre_chart
  let R := E.branch
  let F := D.small R
  let G := E.small R
  have hs := D.subset_cut R
  have ht := E.subset_cut R
  obtain ⟨w,hw⟩ := (D.cut R).finite_toSet.infinite_compl.nonempty
  obtain ⟨a,ha,ha'⟩ := Specialization.algebraic_near w ((isOpen_punctured (D.cut R)).eventually_mem hw)
  let x : punctured (D.cut R) := ⟨a,ha⟩
  let z := F.map x
  obtain ⟨A,C,_,_,hc⟩ := U.variation.exists_regular_realization
  obtain ⟨B,T,_,_,hu⟩ := usual.variation.exists_regular_realization
  obtain ⟨b,hb,hb',he,v,hv,h₀,hm,h₁,h₂⟩ := paired hc hu D E hD hE
    ((D.mem_cut R _).mp ha).1 ha' (D.deriv_small R _ ha)
  have hy : b ∉ E.cut R := (E.mem_branch_cut b).mpr ⟨hb,he.symm ▸ ((D.mem_cut R _).mp ha).2.2⟩
  let y : punctured (E.cut R) := ⟨b,hy⟩
  have hg : G.map y = z := Subtype.ext he
  have hG := covering E hE
  have hW : Stable (character usual.variation (inc ht y)) :=
    (stable_character_iff _ _ E.sites hb').mpr (finite_traceOrbit_rank_two (x:=mark (inc ht y)) hb' usual.variation)
  refine ⟨inc hs x,ha',PlaneFunction.stable_diagram U.variation usual.variation hs ht
    (D.algebraic_cut R E.algebraic_branch) (E.algebraic_cut R E.algebraic_branch) E.algebraic_branch
    (x:=x) (y:=y) (z:=z) ha' hb' (D.arithmetic_value ha') (F:=F) (G:=G) rfl hg
    (D.algebraic_small R) (E.algebraic_small R) hG (E.finite_small R z) hW (k:=4) (by decide) ?_⟩
  exact fun _ _ h => fourth_trace C T hs ht (F:=F) (G:=G) (x:=x) (y:=y) rfl hg hG
    (D.deriv_small R) (E.deriv_small R) hv h₀ hm h₁ h₂ h

end
end ZilberPink.EllipticDyadic
