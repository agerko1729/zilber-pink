import ZilberPink.PointRealizationFactors
import ZilberPink.AndreParametersPowers

/-!
# The number of elliptic factors needed for pointwise realization

One representative per nonquadratic rational projective class
suffices to test the filtration on the point Lie algebra.
-/

namespace ZilberPink.Legendre.Factors

open Coordinates Set UpperCharts
noncomputable section

variable {I : Type} [Finite I] {r : ℕ} {a : Fin r → ℤ} {H : Mat r} {u : I → ℂ}

theorem Decomposition.exists_compression (P : Decomposition a H u) :
    ∃ v : Fin (classes u).ncard → ℂ, Nonempty (Decomposition a H v) := by
  classical
  let C := classes u
  letI : Fintype C := Fintype.ofFinite C
  have he : Fintype.card C = (classes u).ncard := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  let e : C ≃ Fin (classes u).ncard := (Fintype.equivFin C).trans (finCongr he)
  choose f _ hf using (show ∀ c : C, ∃ i, ¬ QuadraticSlope (u i) ∧
    {j | Related (u i) (u j)} = c.val from fun c => c.property)
  let g := f ∘ e.symm
  refine ⟨u ∘ g,⟨⟨P.basis,fun i => P.pos (g i),P.q ∘ g,fun i => P.compatible (g i),?_⟩⟩⟩
  intro X hX
  rw [P.filtration X hX]
  refine ⟨fun h i => h (g i),fun h i => (P.lowers X i).mpr ?_⟩
  have hm : P.lower X ∈ P.directions := ⟨X,hX,rfl⟩
  by_cases hi : QuadraticSlope (u i)
  · by_contra hn
    exact (P.active i).mpr ⟨_,hm,hn⟩ hi
  let c : C := ⟨{j | Related (u i) (u j)},⟨i,hi,rfl⟩⟩
  have hj : Related (u (g (e c))) (u i) := by
    rw [show g (e c) = f c from congrArg f (e.symm_apply_apply c)]
    exact (same_class_iff u _ i).mp (hf c)
  exact (P.related_iff _ _ hi).mp hj _ hm ((P.lowers X _).mp (h (e c)))

variable {S : ModelObj} {V : WeightedVariation S.M 1}

theorem PointDecomposable.match_rank (h : PointDecomposable V) (x : S.X) :
    ∃ y, V.OrbitMatch (ModelObj.origin.joint line standard (V.V.pointOrbitRank x).toNat) x y := by
  obtain ⟨d,s,⟨P⟩⟩ := h x
  rw [P.pointOrbitRank V.weight,Int.toNat_natCast]
  obtain ⟨v,⟨Q⟩⟩ := P.exists_compression
  exact Q.exists_orbitMatch

theorem PointDecomposable.finiteOptima_of_ranks (h : PointDecomposable V)
    (hp : ∀ x, (ModelObj.origin.joint line standard (V.V.pointOrbitRank x).toNat).V.FiniteOptima) :
    V.V.FiniteOptima := by
  let D := ModelObj.origin
  let I := range (fun x => (V.V.pointOrbitRank x).toNat)
  apply V.finiteOptima_of_countable_matches (fun i : I => D.power line i.val)
    (fun i => D.joint line standard i.val)
  · rintro ⟨_,x,rfl⟩
    exact hp x
  intro x
  exact ⟨⟨_,⟨x,rfl⟩⟩,h.match_rank x⟩

theorem PointDecomposable.finiteOptima_of_domain_le_two (h : PointDecomposable V)
    (ha : V.V.data.a (whole S.X) ≤ 2) : V.V.FiniteOptima := by
  apply h.finiteOptima_of_ranks
  intro x
  let D := ModelObj.origin
  let d := (V.V.pointOrbitRank x).toNat
  have hh := (V.V.domain_isGreatest (whole S.X)).2 ⟨x,mem_univ _,rfl⟩
  have hd : (D.joint line standard d).V.data.a (whole (D.power line d).X) ≤ 2 := by
    rw [standard_power_domain]
    unfold d
    omega
  exact (standardParameters.power D line d).finiteOptima_of_domain_le_two
    (external_regular D line d (fun _ => line.M.regular_id)) hd

theorem PointDecomposable.zilberPink_of_domain_le_two (h : PointDecomposable V)
    (ha : V.V.data.a (whole S.X) ≤ 2) : Variation.PullbackZilberPink (A:=S) V.V :=
  V.V.pullbackZilberPink_iff.mpr (h.finiteOptima_of_domain_le_two ha)

end
end ZilberPink.Legendre.Factors
