import ZilberPink.ModularSharpPoints

/-! The maximal rank is attained at infinitely many arithmetic points on each curve. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Set Function Filter
open scoped Topology
noncomputable section

open Coordinates Factors DisjointCusp TriangleCusp ModelObj
variable {k : ℕ} (E : ArrayData (Fin k)) {Y : Subvariety (power k).X}
    (hy : (Y : Set (power k).X) ⊆ graph E.pole E.shift) (hd : sdim Y = 1)
include hy hd

theorem ArrayData.infinite_full (i : Fin k) :
    {x ∈ (Y : Set (power k).X) | (power k).M.AlgebraicPoint x ∧ (joint k).V.pointOrbitRank x = k}.Infinite := by
  choose f hf using fun n => exists_follows (c:=E.shift) (E.sample_ne_pole n)
  let g := origin.slot line k i ∘ f
  have hi : Injective g := fun n m h => E.sample_injective ((hf n).parameter_eq (hf m) (i:=i)
    (congrArg (jInvariant ∘ AffineLine.coord) h))
  refine (infinite_over_slot hy hd i (infinite_range_of_injective hi)).mono ?_
  rintro x ⟨hx,n,hn⟩
  have hs : js (origin.slot line k) x = js (origin.slot line k) (f n) :=
    RelatedValues.ext_slot (hy hx) (mem_graph.mpr (Or.inr ⟨_,hf n⟩)) (i:=i) (congrArg (jInvariant ∘ AffineLine.coord) hn.symm)
  have hv : Follows E.pole E.shift (values (origin.slot line k) x) (E.sample n) :=
    fun j => ⟨AffineLine.coord_notMem _,(hf n j).2.1,(congrFun hs j).trans (hf n j).2.2⟩
  have ht : IsAlgebraic ℚ (js (origin.slot line k) x i) := by
    change IsAlgebraic ℚ (jInvariant (values (origin.slot line k) x i))
    rw [(hv i).2.2]
    have ha (m : ℕ) : IsAlgebraic ℚ (m:ℂ) := isAlgebraic_nat m
    exact (ha _).inv.add (((ha _).neg.sub (ha _)).inv)
  refine ⟨hx,E.algebraic_of_j (hy hx) ht,?_⟩
  rw [rank_ordinary,(E.free_sample n hv).rank,Nat.card_fin]

theorem ArrayData.curve_ranks (hk : 3 ≤ k) :
    (joint k).V.data.a Y = k ∧
      ∀ l : ℤ, {x ∈ (Y : Set (power k).X) | (power k).M.AlgebraicPoint x ∧ (joint k).V.pointOrbitRank x = l}.Infinite ↔
        l = k ∨ l = (k:ℤ)-1 := by
  let i : Fin k := ⟨0,by omega⟩
  have hp := E.infinite_full hy hd i
  obtain ⟨x,hx,_,he⟩ := hp.nonempty
  have ht := (joint k).V.domain_mono (le_whole Y)
  rw [standard_power_domain origin k] at ht
  have htop : (joint k).V.data.a Y = k := le_antisymm ht ((joint k).V.domain_isGreatest Y |>.2 ⟨x,hx,he⟩)
  refine ⟨htop,fun l => ⟨fun h => ?_,?_⟩⟩
  · obtain ⟨y,hy',_,hh⟩ := h.nonempty
    have h₁ := (joint k).V.domain_isGreatest Y |>.2 ⟨y,hy',hh⟩
    have h₂ := E.pattern.spread hk x (hy hx) y (hy hy')
    omega
  rintro (rfl|rfl)
  · exact hp
  exact (E.infinite_drop hk hy hd i).mono fun _ h => ⟨h.1,h.2.1,h.2.2.2⟩

end
end ZilberPink.Legendre.ModularValuation
