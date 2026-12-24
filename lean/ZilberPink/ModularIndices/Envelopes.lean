import ZilberPink.Geometric.Spread
import ZilberPink.ModularIndices.Bounds
import ZilberPink.HeckeSurfaceArithmetic

/-!
# Bounding correspondences with a transcendental specialization

Spread a complex input in an arithmetic family. For each optimum the
arithmetic envelope of its parameter and its points stays optimal for
the pulled-back variation. A transcendental coordinate moves on the
envelope. Apply the bound for moving coordinates there, then project
onto the remaining constant arithmetic coordinates.
-/

/-! ## Transcendental isogenies become moving relations after spreading -/

namespace ZilberPink.Legendre.HeckeExcess.Orbit

open Set Coordinates TriangleCusp DisjointCusp ModelObj Factors AffineLine IsogenyHeight
open private level level_closed from ZilberPink.ModularIndices.Bounds
noncomputable section

variable {k : ℕ} {Z : Subvariety (power k).X} {i j : Fin k}
local notation "stable" => DisjointCusp.stable

private theorem parameter_act (σ : ArithmeticAut) (x : (power k).X) (i : Fin k) :
    parameters ((stable k).act σ x) i = σ (parameters x i) :=
  (ordinary_parameters k).equivariant i σ x

private theorem moving_on_envelope {x : (power k).X} (hx : x ∈ (Z : Set (power k).X))
    (ht : ¬ IsAlgebraic ℚ (parameters x i)) : i ∉ frozen ((stable k).envelope Z) := by
  rintro ⟨c,hc⟩
  apply ht
  apply algebraic_of_finite_orbit
  refine (finite_singleton c).subset ?_
  rintro _ ⟨σ,rfl⟩
  change σ (parameters x i) = c
  rw [← parameter_act]
  exact hc ((stable k).mapsTo_envelope Z σ ((stable k).le_envelope Z hx))

private theorem level_defined (i j : Fin k) {n : ℕ} (hn : 0 < n) :
    Chow.DefinedOverAlgebraics (power k).M.chow (level i j n) := by
  apply (stable k).defined_of_mapsTo (level_closed i j hn)
  intro σ u hu
  change CM.Correspondence n (jInvariant (parameters ((stable k).act σ u) i))
    (jInvariant (parameters ((stable k).act σ u) j))
  rw [parameter_act, parameter_act]
  change CM.Correspondence n (jInvariant (σ.toRingEquiv (parameters u i)))
    (jInvariant (σ.toRingEquiv (parameters u j)))
  rwa [← map_jInvariant, ← map_jInvariant, CM.correspondence_map_iff hn]

/-- At one point of the member, all algebraic values and all Hecke levels
persist on its entire arithmetic envelope. -/
private theorem generic_arithmetic (Z : Subvariety (power k).X) :
    ∃ x ∈ (Z : Set (power k).X), (∀ i, IsAlgebraic ℚ (parameters x i) → i ∈ frozen Z) ∧
      ∀ i j n, 0 < n → x ∈ level i j n → ((stable k).envelope Z : Set (power k).X) ⊆ level i j n := by
  obtain ⟨x,hx,he,_⟩ := (joint k).V.exists_point_envelope_max (stable k) Z
  have ht {C : Set (power k).X} (h : Chow.DefinedOverAlgebraics (power k).M.chow C) (hy : x ∈ C) :
      ((stable k).envelope Z : Set (power k).X) ⊆ C := by
    rw [←he]
    exact (power k).M.arithmeticClosure_minimal h (singleton_subset_iff.mpr hy)
  refine ⟨x,hx,fun i hi => ?_,fun i j n hn => ht (level_defined i j hn)⟩
  let f := origin.slot line k i
  have hf : Chow.DefinedOverAlgebraics (power k).M.chow (f ⁻¹' {f x}) := by
    apply (stable k).defined_of_mapsTo (isClosed_singleton.preimage (origin.slot_regular line k i).continuous)
    intro σ y hy
    apply coord_injective
    change parameters ((stable k).act σ y) i = parameters x i
    rw [parameter_act, show parameters y i = parameters x i from congrArg coord hy,σ.fix hi]
  exact ⟨_,fun y hy => congrArg coord (ht hf rfl ((stable k).le_envelope Z hy))⟩

/-- It is essential to select one level before taking the envelope.
The union of all Hecke correspondences need not be closed. -/
private theorem envelope_match
    (h : ∀ x ∈ (Z : Set (power k).X), PeriodMatch (parameters x i) (parameters x j)) :
    ∀ x ∈ ((stable k).envelope Z : Set (power k).X), PeriodMatch (parameters x i) (parameters x j) := by
  obtain ⟨x,hx,_,he⟩ := generic_arithmetic Z
  obtain ⟨n,hn,hc⟩ := (periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mp (h x hx)
  exact fun u hu => (periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr
    ⟨n,hn,he i j n hn hc hu⟩

/-- A uniform bound for persistent matches with at least one transcendental
specialization. It applies even when both slots are constant on the member. -/
theorem transcendental_index_bound {Y : Set (power k).X} (hc : IsClosed Y) :
    ∃ N : ℕ, ∀ Z ∈ optima (joint k).V.data.e (inside Y), ∀ i j : Fin k,
      (∀ x ∈ (Z : Set (power k).X), PeriodMatch (parameters x i) (parameters x j)) →
      (∃ x ∈ (Z : Set (power k).X), ¬ IsAlgebraic ℚ (parameters x i) ∨ ¬ IsAlgebraic ℚ (parameters x j)) →
      ∀ x ∈ (Z : Set (power k).X), matchIndex (parameters x i) (parameters x j) ≤ N := by
  have hs : (joint k).V.ArithmeticSpecials (B := power k) :=
    fun _ h => standard_power_special_defined origin k origin_stable h
  obtain ⟨B,C,f,hf,hC,he⟩ := hs.exists_optimal_spread (stable k) hc
  obtain ⟨N,hN⟩ := moving_index_bound hf hC
  refine ⟨N, fun Z hZ i j hm ⟨x,hx,ht⟩ y hy => ?_⟩
  obtain ⟨W,hW,hg⟩ := he Z hZ
  specialize hN W hW
  rw [hg] at hN
  have hij := (hm x hx).algebraic_iff (coord_notMem _) (coord_notMem _)
  exact hN i j (moving_on_envelope hx (ht.elim id fun h => mt hij.mp h))
    (moving_on_envelope hx (ht.elim (fun h => mt hij.mpr h) id))
    (envelope_match hm) y ((stable k).le_envelope Z hy)

/-- For optimal points, unmatched slots have index zero. -/
theorem transcendental_point_index_bound {Y : Set (power k).X} (hc : IsClosed Y) :
    ∃ N : ℕ, ∀ x : (power k).X, point x ∈ optima (joint k).V.data.e (inside Y) →
      ∀ i j : Fin k, (¬ IsAlgebraic ℚ (parameters x i) ∨ ¬ IsAlgebraic ℚ (parameters x j)) →
        matchIndex (parameters x i) (parameters x j) ≤ N := by
  obtain ⟨N,hN⟩ := transcendental_index_bound hc
  refine ⟨N,fun x hx i j ht => ?_⟩
  rcases Nat.eq_zero_or_pos (matchIndex (parameters x i) (parameters x j)) with hz|hp
  · rw [hz]; exact Nat.zero_le _
  have hm := (matchIndex_pos_iff (coord_notMem _) (coord_notMem _)).mp hp
  exact hN _ hx i j (by rintro _ rfl; exact hm) ⟨x,rfl,ht⟩ x rfl

end
end ZilberPink.Legendre.HeckeExcess.Orbit

/-!
## Projecting onto the algebraic relations of optimal subvarieties

After spreading, the only slots needed for a finiteness test are the
constant CM slots and the constant algebraic slots that match another
constant slot. The test may retain additional algebraic coordinates.
-/

namespace ZilberPink.Legendre.HeckeExcess.Orbit
open Set Coordinates DisjointCusp TriangleCusp Factors AffineLine IsogenyHeight
open private project_constant finite_over_projection from ZilberPink.ModularIndices.Bounds

noncomputable section

variable {k : ℕ} {Z : Subvariety (power k).X} {x : (power k).X} {i : Fin k}

def arithmeticSlots (Z : Subvariety (power k).X) (x : (power k).X) : Set (Fin k) :=
  {i ∈ frozen Z | parameters x i ∈ exceptional ∨ IsAlgebraic ℚ (parameters x i) ∧
    ∃ j ∈ frozen Z, i ≠ j ∧ PeriodMatch (parameters x i) (parameters x j)}

theorem algebraic_of_mem_arithmeticSlots (hi : i ∈ arithmeticSlots Z x) :
    IsAlgebraic ℚ (parameters x i) :=
  hi.2.elim exceptional_algebraic And.left

variable {X : Set (power k).X} (hX : IsClosed X)
  (Q : ∀ m : ℕ, (power m).X → Prop)
  (hQ : ∀ (m : ℕ) (Y : Subvariety (power m).X),
    {x : (power m).X | point x ∈ optima (joint m).V.data.e (inside (Y : Set _)) ∧ Q m x}.Finite)

include hX hQ
theorem finite_of_selected_slots :
    {Z ∈ optima (joint k).V.data.e (inside X) | ∀ x ∈ (Z : Set (power k).X),
      ∃ S : Set (Fin k), arithmeticSlots Z x ⊆ S ∧ (∀ i ∈ S, IsAlgebraic ℚ (parameters x i)) ∧
        Q _ (projection (places S) x)}.Finite := by
  let a : (power 0).X := Classical.arbitrary _
  let R := fun m (A : Subvariety (power m).X) => ∃ v, A = point v ∧ Q m v
  have hr (m) (Y : Subvariety (power m).X) :
      {A ∈ optima (system a m).data.e (inside (Y : Set _)) | R m A}.Finite := by
    have he : (system a m).data.e = (joint m).V.data.e := funext fun Z =>
      defect_on_slice a Z (fun _ _ _ ⟨i,_⟩ => Fin.elim0 i)
    rw [he]
    refine ((hQ m Y).image point).subset ?_
    rintro _ ⟨h,v,rfl,hv⟩
    exact ⟨v,⟨h,hv⟩,rfl⟩
  obtain ⟨N,hN⟩ := transcendental_index_bound hX
  apply (finite_iUnion fun S : Set (Fin k) => finite_over_projection a S N (R _) (hr _) hX).subset
  rintro Z ⟨ho,h⟩
  obtain ⟨x,hx,hf,hg⟩ := generic_arithmetic Z
  obtain ⟨S,hs,ha,hv⟩ := h x hx
  have hp := project_constant S hx (by
    intro i hi y hy
    obtain ⟨c,hc⟩ := hf i (ha i hi)
    exact (hc hy).trans (hc hx).symm)
  have ht {i j : Fin k} (hi : i ∉ S) (hij : i ≠ j) (hm : PeriodMatch (parameters x i) (parameters x j)) :
      ¬ IsAlgebraic ℚ (parameters x i) := by
    intro hu
    have hv := (hm.algebraic_iff (coord_notMem _) (coord_notMem _)).mp hu
    exact hi (hs ⟨hf i hu,.inr ⟨hu,j,hf j hv,hij,hm⟩⟩)
  refine mem_iUnion_of_mem S ⟨ho,⟨_,hp,hv⟩,x,hx,hp,?_,?_⟩
  · intro i hi
    refine ⟨?_,fun j hj hm => ?_⟩
    · rintro (he|⟨j,_⟩)
      · exact hi (hs ⟨hf i (exceptional_algebraic he),.inl he⟩)
      exact Fin.elim0 j
    exact ht hi (fun he => hi (he.symm ▸ hj)) (Related.symm hm)
      ((hm.algebraic_iff (coord_notMem _) (coord_notMem _)).mp (ha j hj))
  intro i hi j _ hij hm
  obtain ⟨hn,hc⟩ := matchIndex_spec (coord_notMem _) (coord_notMem _) hm
  have hu := Subset.trans ((DisjointCusp.stable k).le_envelope Z) (hg i j _ hn hc)
  have hb := hN Z ho i j (fun y hy =>
    (periodMatch_iff_correspondence (coord_notMem _) (coord_notMem _)).mpr ⟨_,hn,hu hy⟩)
    ⟨x,hx,.inl (ht hi hij hm)⟩ x hx
  exact ⟨_,⟨hn,hb⟩,hu⟩

theorem finite_of_arithmeticSlots :
    {Z ∈ optima (joint k).V.data.e (inside X) | ∀ x ∈ (Z : Set (power k).X),
      Q _ (projection (places (arithmeticSlots Z x)) x)}.Finite :=
  (finite_of_selected_slots hX Q hQ).subset fun _ h =>
    ⟨h.1,fun x hx => ⟨_,Subset.rfl,fun _ hi => algebraic_of_mem_arithmeticSlots hi,h.2 x hx⟩⟩

end
end ZilberPink.Legendre.HeckeExcess.Orbit
