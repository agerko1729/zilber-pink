import ZilberPink.HeckeSurfaceInvariants

/-!
# Simultaneous matches on projected divisors

In dimensions at least two we only need the geometric
finiteness of matching curves on a surface and the
codimension-one theorem in defect at most one.
-/

namespace ZilberPink.Legendre.HeckeDivisor

open Set Function Coordinates ModelObj Factors DisjointCusp AffineLine TriangleCusp
noncomputable section

def paired (Z : Subvariety (power 4).X) : Prop :=
  ∀ x ∈ (Z : Set (power 4).X), TwoPairs (values (origin.slot line 4) x)

theorem paired.rank {Z : Subvariety (power 4).X} (h : paired Z) : (joint 4).V.data.a Z ≤ 2 := by
  obtain ⟨x,hx,he⟩ := ((joint 4).V.domain_isGreatest Z).1
  rw [←he,rank_ordinary]
  exact_mod_cast (h x hx).rank

theorem bound_four {Y : Subvariety (power 4).X} (hd : 2 ≤ sdim Y) (ha : (joint 4).V.data.a Y = 4) : Bound Y paired := by
  let hf := origin.slot_regular line 4
  have hi : Injective (values (origin.slot line 4)) :=
    fun _ _ h => origin.power_ext line (Subsingleton.elim ..) (fun i => coord_injective (congrFun h i))
  by_cases he : sdim Y = 2
  · let T := HeckeSurface.curves (origin.slot line 4) Y
    letI : Finite T := (HeckeSurface.finite_curves hf hi he.le (free_of_full ha)).to_subtype
    obtain ⟨hc,hn⟩ := bounds_union (Y:=Y) (D:=fun Z : T => (Z.val : Set (power 4).X)) (fun Z => by
      refine ⟨Z.val.isClosed,fun hh => ?_⟩
      have h := (sdim_strictMono (power 4).smooth.1).monotone (show Y ≤ Z.val from hh)
      rw [he,Z.property.2.1] at h
      omega)
    refine ⟨_,hc,hn,fun Z hZ hZ' hp => ?_⟩
    have hh := hp.rank
    have hk := sdim_strictMono (power 4).smooth.1 (lt_of_le_of_ne hZ (fun e => by rw [e,ha] at hh;omega))
    have hT : Z ∈ T := ⟨hZ,by omega,hp⟩
    exact subset_iUnion (fun Z : T => (Z.val : Set (power 4).X)) ⟨Z,hT⟩
  have ht : (joint 4).V.data.e Y ≤ 1 := by rw [Variation.source_defect_sdim,ha];omega
  obtain ⟨A,hA,hn,hs⟩ := bound_divisors (ordinary_decomposition 4) hf hi ht
  refine ⟨A,hA,hn,fun Z hz hd' hp => hs _ hz hd' ?_⟩
  have h := hp.rank
  change (joint 4).V.data.e Z < (joint 4).V.data.e Y
  rw [Variation.source_defect_sdim,Variation.source_defect_sdim,ha]
  omega

def eligibleThree (Y Z : Subvariety (power 3).X) : Prop :=
  sdim Y = 1 → sdim Z = 0 → (optima (joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite

def eligibleFour (Y Z : Subvariety (power 4).X) : Prop :=
  sdim Y = 1 → sdim Z = 0 → (coincidences Y).Finite

theorem bound_three_eligible {Y : Subvariety (power 3).X} (ha : (joint 3).V.data.a Y = 3) :
    Bound Y (fun Z => (joint 3).V.data.a Z ≤ 1 ∧ eligibleThree Y Z) := by
  by_cases hd : 2 ≤ sdim Y
  · obtain ⟨A,hA,hn,hs⟩ := bound_triple hd ha
    exact ⟨A,hA,hn,fun Z hz hd' he => hs Z hz hd' he.1⟩
  by_cases h : (optima (joint 3).V.data.e (inside (Y : Set (power 3).X))).Finite
  · obtain ⟨D,hD,he,hs⟩ := Variation.boundsDrops_of_finite h
    refine ⟨D,hD,he.not_ge,fun Z hz hd' hh => hs _ hz ?_⟩
    rw [Variation.source_defect_sdim,Variation.source_defect_sdim,ha]
    have ht := hh.1
    omega
  refine ⟨∅,isClosed_empty,Y.isIrreducible.nonempty.not_subset_empty,fun Z hz _ hh => ?_⟩
  have h₁ := hh.1
  have ht := sdim_strictMono (power 3).smooth.1 (lt_of_le_of_ne hz (fun e => by rw [e,ha] at h₁;omega))
  have hu : 0 ≤ sdim Z := Int.natCast_nonneg _
  exact (h (hh.2 (by omega) (by omega))).elim

theorem bound_four_eligible {Y : Subvariety (power 4).X} (ha : (joint 4).V.data.a Y = 4) :
    Bound Y (fun Z => paired Z ∧ eligibleFour Y Z) := by
  letI := (power 4).M.t1
  by_cases hd : 2 ≤ sdim Y
  · obtain ⟨A,hA,hn,hs⟩ := bound_four hd ha
    exact ⟨A,hA,hn,fun Z hz hd' he => hs Z hz hd' he.1⟩
  by_cases h : (coincidences Y).Finite
  · obtain ⟨x,hx,he⟩ := free_of_full ha
    have hn : ¬ (Y : Set (power 4).X) ⊆ coincidences Y := fun hh => he.2 0 1 (by decide) (hh hx).2.1
    exact ⟨_,h.isClosed,hn,fun _ hz _ hh x hx' => ⟨hz hx',hh.1 x hx'⟩⟩
  refine ⟨∅,isClosed_empty,Y.isIrreducible.nonempty.not_subset_empty,fun Z hz _ hh => ?_⟩
  have h₁ := hh.1.rank
  have ht := sdim_strictMono (power 4).smooth.1 (lt_of_le_of_ne hz (fun e => by rw [e,ha] at h₁;omega))
  have hu : 0 ≤ sdim Z := Int.natCast_nonneg _
  exact (h (hh.2 (by omega) (by omega))).elim

end
end ZilberPink.Legendre.HeckeDivisor
