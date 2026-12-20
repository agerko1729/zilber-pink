import ZilberPink.ModularSharpFibers
import ZilberPink.AndreSpecialCurves

/-! Every curve in the rational family has infinitely many arithmetic points losing exactly one class. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Set Function Filter
open scoped Topology
noncomputable section

open Coordinates Factors DisjointCusp TriangleCusp ModelObj
variable {k : ℕ} {a c : Vec k} {Y : Subvariety (power k).X}

theorem infinite_over_slot (hy : (Y : Set (power k).X) ⊆ graph a c) (hd : sdim Y = 1) (i : Fin k)
    {S : Set line.X} (hs : S.Infinite) : ((Y : Set (power k).X) ∩ origin.slot line k i ⁻¹' S).Infinite := by
  intro hf
  apply hs (((hf.image (origin.slot line k i)).union (omitted_slot hy hd i)).subset ?_)
  intro y h
  by_cases hh : y ∈ origin.slot line k i '' (Y : Set (power k).X)
  · obtain ⟨z,hz,rfl⟩ := hh
    exact Or.inl ⟨z,⟨hz,h⟩,rfl⟩
  exact Or.inr hh

theorem Pattern.rank_of_exceptional (H : Pattern a c) (hk : 3 ≤ k) {x : (power k).X}
    (hx : x ∈ graph a c) {i : Fin k} (he : AffineLine.coord (origin.slot line k i x) ∈ exceptional) :
    (joint k).V.pointOrbitRank x = (k:ℤ)-1 := by
  rw [rank_ordinary]
  have hl := H.rank_bound (by simpa using hk) (mem_graph.mp hx)
  rw [Nat.card_fin] at hl
  let u := values (origin.slot line k) x
  have hu : {j | u j ∉ exceptional} ⊂ univ :=
    lt_of_le_of_ne (subset_univ _) (fun h => h.ge (mem_univ i) he)
  have ht : (parameterClasses u).ncard < k := by
    have hh := ncard_lt_ncard hu (toFinite univ)
    rw [ncard_univ,Nat.card_fin] at hh
    exact (ncard_image_le (toFinite _)).trans_lt hh
  change (parameterClasses (values (origin.slot line k) x)).ncard < k at ht
  omega

theorem ArrayData.infinite_drop (E : ArrayData (Fin k)) (hk : 3 ≤ k) (hy : (Y : Set (power k).X) ⊆ graph E.pole E.shift)
    (hd : sdim Y = 1) (i : Fin k) :
    {x ∈ (Y : Set (power k).X) | (power k).M.AlgebraicPoint x ∧ AffineLine.coord (origin.slot line k i x) ∈ exceptional ∧
      (joint k).V.pointOrbitRank x = (k:ℤ)-1}.Infinite := by
  refine (infinite_over_slot hy hd i PeriodSquare.infinite_CM_parameters).mono ?_
  rintro x ⟨hx,he⟩
  exact ⟨hx,E.algebraic_of_j (hy hx) (i:=i) (exceptional_j_algebraic he),he,E.pattern.rank_of_exceptional hk (hy hx) he⟩

end
end ZilberPink.Legendre.ModularValuation
