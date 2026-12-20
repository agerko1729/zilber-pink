import ZilberPink.HeckeSlicesEquation

/-!
# Constant coordinates and projections of Legendre powers
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Function Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine
noncomputable section
variable {k l : ℕ} {Z Y : Subvariety (power k).X}

def frozen (Z : Subvariety (power k).X) :=
  {i | ∃ c, (Z : Set (power k).X) ⊆ {z | parameters z i = c}}

theorem frozen_anti (h : Z ≤ Y) : frozen Y ⊆ frozen Z := by
  rintro i ⟨c,hc⟩
  exact ⟨c,Subset.trans h hc⟩

theorem closed_test (p : PrimeChart.Pol k) : IsClosed {x : (power k).X | MvPolynomial.eval (Invariants x) p = 0} := by
  have h := (AffinePrincipal.closed_zero (1 : PrimeChart.Pol k) one_ne_zero p).preimage
    (regular_js (origin.slot_regular line k)).continuous
  simpa only [preimage_setOf_eq,comp_apply,into,AffinePrincipal.back_into,Invariants] using h

theorem surjective_invariants (k : ℕ) : Surjective (Invariants (k:=k)) := by
  intro u
  choose y hy he hh using fun i => exists_jInvariant (u i)
  let v i : Space twice := AffineLine.of (y i) (by simp [twice,hy i,he i])
  let f (i : Fin k) (_ : origin.X) := v i
  let x := select (S:=origin) f id (Classical.arbitrary origin.X)
  have hx : parameters x = y := select_values id (Classical.arbitrary origin.X)
  exact ⟨x,funext fun i => (congrArg jInvariant (congrFun hx i)).trans (hh i)⟩

abbrev project (e : Fin l → Fin k) (Z : Subvariety (power k).X) := (projection_regular e).imageClosure Z

theorem project_full (e : Fin l → Fin k) (he : Injective e) (hy : (joint k).V.data.a Y = k) :
    (joint l).V.data.a (project e Y) = l := by
  obtain ⟨x,hx,h⟩ := free_of_full hy
  exact select_full Y (origin.slot_regular line k) e ⟨x,hx,h.restrict he⟩

theorem project_zero (e : Fin l → Fin k) (h : (joint k).V.data.e Z = 0) :
    (joint l).V.data.e (project e Z) = 0 := by
  have hi : Injective (fun x => (projection e x,parameters x)) := fun _ _ h => parameters_injective (congrArg Prod.snd h)
  have hu (x : (power k).X) (i : Fin l) : origin.slot line k (e i) x = origin.slot line l i (projection e x) :=
    coord_injective (congrFun (projection_values e x).symm i)
  exact le_antisymm ((Parameters.projection_defect (projection_regular e) (origin.slot_regular line k) hi e hu
    (ordinary_decomposition k) (ordinary_decomposition l) Z).trans_eq h) (nonneg _)

theorem project_invariants (e : Fin l → Fin k) (x : (power k).X) :
    Invariants (projection e x) = Invariants x ∘ e :=
  funext fun i => congrArg jInvariant (congrFun (projection_values e x) i)

theorem project_frozen (e : Fin l → Fin k) : e '' frozen (project e Z) ⊆ frozen Z := by
  rintro _ ⟨i,⟨c,h⟩,rfl⟩
  refine ⟨c,fun x hx => ?_⟩
  exact (congrFun (projection_values e x) i).symm.trans (h (subset_closure ⟨x,hx,rfl⟩))

theorem frozen_project_le (e : Fin l → Fin k) (he : Injective e) : (frozen (project e Z)).ncard ≤ (frozen Z).ncard := by
  rw [← ncard_image_of_injective _ he]
  exact ncard_mono (project_frozen e)

theorem project_moves {S : Set (Fin k)} (h : frozen Z ⊆ S) : Varying (project (places Sᶜ) Z) :=
  fun i c hc => places_mem Sᶜ i (h (project_frozen _ ⟨i,⟨c,hc⟩,rfl⟩))

theorem frozen_agree {x y : (power k).X} (hx : x ∈ (Z : Set (power k).X)) (hy : y ∈ (Z : Set (power k).X))
    {i : Fin k} (hi : i ∈ frozen Z) : Invariants x i = Invariants y i := by
  obtain ⟨c,hc⟩ := hi
  exact congrArg jInvariant ((hc hx).trans (hc hy).symm)

theorem pull_proper (e : Fin l → Fin k) {D : Set (power l).X} (hD : IsClosed D)
    (hn : ¬ (project e Y : Set (power l).X) ⊆ D) :
    IsClosed (projection e ⁻¹' D) ∧ ¬ (Y : Set (power k).X) ⊆ projection e ⁻¹' D :=
  ⟨hD.preimage (projection_regular e).continuous,fun h => hn (closure_minimal (image_subset_iff.mpr h) hD)⟩

end
end ZilberPink.Legendre.HeckeExcess
