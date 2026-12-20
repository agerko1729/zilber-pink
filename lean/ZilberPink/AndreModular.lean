import ZilberPink.AndreModularBranch

/-!
# André's finiteness criterion for a polynomial in two modular invariants
-/

namespace ZilberPink.Legendre.Andre

open Set Coordinates UpperCharts AffineLine PeriodSquare CM AtInfinity
noncomputable section

def CMZeros (P : Bivar) : Set (ℂ × ℂ) :=
  {z | z.1 ∈ singular ∧ z.2 ∈ singular ∧ value P z.1 z.2 = 0}

theorem infinite_singular : singular.Infinite := by
  intro hh
  have hj := hh.biUnion fun t _ => finite_jInvariant_fiber t
  apply infinite_CM_parameters
  refine (hj.preimage (show Function.Injective (coord : Space twice → ℂ) from coord_injective).injOn).subset ?_
  intro x hx
  exact mem_iUnion₂.mpr ⟨_,singular_eq.symm ▸ mem_image_of_mem _ hx,hx.1,hx.2.1,rfl⟩

private theorem frac_singular {A : MatZ} (hA : 0 < A.det) {z : ℂ} (hz : 0 < z.im) (hq : QuadraticSlope z) :
    j (frac A z) ∈ singular := by
  have hp := frac_pos hA hz
  have hm := (frac_eq_iff_matches hA hz).mp rfl
  let n := A.det.toNat
  have hn : A.det = (n:ℤ) := (Int.toNat_of_nonneg hA.le).symm
  have hr := IsogenyHeight.BoundedMatch.related hz hp (b:=n) ⟨n,by omega,le_rfl,A,hn,hm⟩
  refine ⟨_,⟨hp,?_⟩,rfl⟩
  let D := (Factors.Decomposition.single (I:=Unit) hz).plus (Factors.Decomposition.single (I:=Unit) hp)
  by_contra hh
  exact D.related_active (i:=Sum.inr ()) (j:=Sum.inl ()) hh hr hq

variable {P : Bivar}

theorem ContainsSpecial.infinite (h : ContainsSpecial P) : (CMZeros P).Infinite := by
  intro hf
  apply infinite_singular
  rcases h with ⟨c,hc,h⟩ | ⟨c,hc,h⟩ | ⟨A,ha,h⟩
  · exact (hf.image Prod.snd).subset fun x hx => ⟨(c,x),⟨hc,hx,h x⟩,rfl⟩
  · exact (hf.image Prod.fst).subset fun x hx => ⟨(x,c),⟨hx,hc,h x⟩,rfl⟩
  refine (hf.image Prod.fst).subset ?_
  rintro _ ⟨z,⟨hz,hq⟩,rfl⟩
  exact ⟨(j z,j (frac A z)),⟨⟨z,⟨hz,hq⟩,rfl⟩,frac_singular ha hz hq,h z hz⟩,rfl⟩

theorem finite_of_no_special (hp : ¬ContainsSpecial P) : (CMZeros P).Finite := by
  letI := M.noetherian
  let A := {x : Plane | value P (js x).1 (js x).2 = 0}
  have ha : IsClosed A := closed_j_relation P 0 1
  have hs : ¬univ ⊆ A := by
    intro hh
    apply hp
    obtain ⟨x,hx⟩ := infinite_singular.nonempty
    refine .inl ⟨x,hx,fun y => ?_⟩
    obtain ⟨t,ht⟩ := js_surjective (x,y)
    have hm : value P (js t).1 (js t).2 = 0 := hh (mem_univ t)
    rwa [ht] at hm
  have hc (C : Subvariety Plane) (hC : C ∈ maximalMembers (inside A)) :
      ((C : Set Plane) ∩ simultaneous).Finite := by
    have hn : C ≠ whole Plane := fun he => hs (show (whole Plane : Set Plane) ⊆ A from he ▸ hC.1)
    have hd := sdim_strictMono smooth_plane.1 (lt_of_le_of_ne (le_whole C) hn)
    rw [dim_plane] at hd
    by_contra hf
    exact hp (contains_of_curve ((infinite_iff_specialCurve (by omega)).mp hf) hC.1)
  refine (((finite_maximalMembers_inside ha).biUnion hc).image js).subset ?_
  rintro ⟨x,y⟩ ⟨hx,hy,hp'⟩
  rw [singular_eq] at hx hy
  obtain ⟨a,ha',rfl⟩ := hx
  obtain ⟨b,hb',rfl⟩ := hy
  let x : Plane := ⟨of a (by simp [twice,ha'.1,ha'.2.1]),of b (by simp [twice,hb'.1,hb'.2.1])⟩
  letI := M.t1
  obtain ⟨C,hC,hx⟩ := exists_maximal_inside ha (show point x ∈ inside A from singleton_subset_iff.mpr hp')
  exact ⟨x,mem_iUnion₂.mpr ⟨C,hC,hx rfl,ha',hb'⟩,rfl⟩

/-- An arbitrary complex bivariate polynomial vanishes at infinitely
many distinct pairs of singular moduli exactly when it vanishes on
a CM coordinate line or a modular curve. -/
theorem infinite_iff_containsSpecial (P : Bivar) : (CMZeros P).Infinite ↔ ContainsSpecial P :=
  ⟨fun h => by_contra fun hn => h (finite_of_no_special hn),ContainsSpecial.infinite⟩

end
end ZilberPink.Legendre.Andre
