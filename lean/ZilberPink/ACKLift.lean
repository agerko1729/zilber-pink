import ZilberPink.ACIHeight
import ZilberPink.ZMLift
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Simultaneous lifts over the half plane

A periodic map from the upper half plane into the
base of a finite covering has finitely many lifts.
They exhaust each fiber and have a common period.
-/

namespace ZilberPink.Energy.Hermitian.EndCover

open Set Filter
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {π : X → Y}
    (hπ : IsCoveringMap π) (hfin : ∀ y, (π ⁻¹' {y}).Finite)

include hπ hfin

theorem exists_periodic_lifts {g : ℂ → Y} (hg : ContinuousOn g upper) (k : ℝ)
    (hp : ∀ z ∈ upper, ∀ m : ℕ, g (z + ((m*stride k : ℝ) : ℂ)) = g z) :
    ∃ (I : Type) (_ : Finite I) (m : ℕ) (L : I → ℂ → X), 0 < m ∧
      (∀ i, ContinuousOn (L i) upper) ∧ (∀ z ∈ upper, π ⁻¹' {g z} = range (fun i => L i z)) ∧
      ∀ i z, z ∈ upper → L i (z + ((m*stride k : ℝ) : ℂ)) = L i z := by
  classical
  letI := isOpen_upper.locPathConnectedSpace
  letI := simple_upper.simplyConnectedSpace
  let G : C(upper,Y) := ⟨upper.restrict g,continuousOn_iff_continuous_restrict.mp hg⟩
  let I := {f : C(upper,X) // π ∘ f = G}
  let b : upper := ⟨Complex.I,mem_upper⟩
  let T := π ⁻¹' {g Complex.I}
  haveI : Finite T := (hfin _).to_subtype
  let s : I → T := fun f => ⟨f.val b,congrFun f.property b⟩
  have hi : Function.Injective s := by
    intro i j he
    have hh := hπ.eq_of_comp_eq i.val.continuous j.val.continuous
      (i.property.trans j.property.symm) b (congrArg Subtype.val he)
    exact Subtype.ext (ContinuousMap.ext fun z => congrFun hh z)
  haveI : Finite I := Finite.of_injective s hi
  let L := fun (i : I) z => if h : z ∈ upper then i.val ⟨z,h⟩ else i.val b
  have hc (i : I) : ContinuousOn (L i) upper := by
    rw [continuousOn_iff_continuous_restrict,show upper.restrict (L i) = i.val from funext fun z => dif_pos z.property]
    exact i.val.continuous
  have he (i : I) (z) (hz : z ∈ upper) : π (L i z) = g z := by
    rw [show L i z = _ from dif_pos hz]
    exact congrFun i.property ⟨z,hz⟩
  have hcov (z) (hz : z ∈ upper) : π ⁻¹' {g z} = range (fun i => L i z) := by
    refine Subset.antisymm (fun x hx => ?_) (fun x ⟨i,he'⟩ => he' ▸ he i z hz)
    obtain ⟨F,⟨hf,hF⟩,_⟩ := hπ.existsUnique_continuousMap_lifts G ⟨z,hz⟩ x hx
    exact ⟨⟨F,hF⟩,(dif_pos hz).trans hf⟩
  let t := fun m : ℕ => Complex.I + ((m*stride k : ℝ) : ℂ)
  have ht (m) : t m ∈ upper := shift_upper mem_upper _
  let A : ℕ → I → T := fun m i => ⟨L i (t m),(he _ _ (ht m)).trans (hp _ mem_upper m)⟩
  obtain ⟨j,l,hj,hl⟩ : ∃ j l : ℕ, j < l ∧ A j = A l := by
    obtain ⟨j,l,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite A
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨j,l,h,he⟩
    exact ⟨l,j,h,he.symm⟩
  let d := ((l-j : ℕ) : ℝ) * stride k
  have hd : t j + (d : ℂ) = t l := by
    dsimp only [t,d]
    rw [Nat.cast_sub hj.le,sub_mul,Complex.ofReal_sub]
    abel
  refine ⟨I,inferInstance,l-j,L,Nat.sub_pos_of_lt hj,hc,hcov,fun i => ?_⟩
  have hf : ContinuousOn (fun z => L i (z + (d : ℂ))) upper :=
    (hc i).comp (continuous_id.add continuous_const).continuousOn (fun _ hz => shift_upper hz _)
  have hh : L i (t j + (d : ℂ)) = L i (t j) := by
    rw [hd]
    exact congrArg Subtype.val (congrFun hl.symm i)
  apply hπ.eqOn_of_comp_eqOn simple_upper.isPathConnected.isConnected.isPreconnected hf (hc i) _ (ht j) hh
  exact fun z hz => (he i _ (shift_upper hz d)).trans ((hp z hz (l-j)).trans (he i z hz).symm)

end ZilberPink.Energy.Hermitian.EndCover
