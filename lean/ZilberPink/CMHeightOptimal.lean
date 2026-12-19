import ZilberPink.CMHeightPower
import ZilberPink.PeriodSquareOptima

/-!
# Arithmetic optimal height on every closed input of the Legendre square

The largest arithmetic part of a closed input has only finitely
many irreducible components. Every arithmetic optimum strictly
below one of them has orbit dimension zero, by the defect drop.
-/

namespace ZilberPink

open Coordinates Set
noncomputable section

section
variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

theorem Coordinates.ProjectiveModel.StableOverAlgebraics.finite_arithmetic_components
    (hM : M.StableOverAlgebraics) {S : Set X} (hs : IsClosed S) :
    ∃ F : Set (Subvariety X), F.Finite ∧ F ⊆ M.arithmeticInside S ∧
      ∀ Z ∈ M.arithmeticInside S, ∃ Y ∈ F, Z ≤ Y := by
  letI := M.noetherian
  let T := ⋃ Y : M.arithmeticInside S, (Y.val : Set X)
  have ht : closure T ⊆ S := closure_minimal (iUnion_subset fun Y => Y.property.1) hs
  have ha : Chow.DefinedOverAlgebraics M.chow (closure T) := by
    apply (hM.definedOverAlgebraics_iff_invariant isClosed_closure).mpr
    intro σ
    rw [(hM.act σ).image_closure]
    unfold T
    rw [image_iUnion]
    exact congrArg closure (iUnion_congr fun Y => hM.image_eq_of_definedOverAlgebraics Y.property.2 σ)
  refine ⟨maximalMembers (inside (closure T)),finite_maximalMembers_inside isClosed_closure,
    fun _ h => ⟨h.1.trans ht,hM.component_defined isClosed_closure ha h⟩,fun Z hZ => ?_⟩
  exact exists_maximal_inside isClosed_closure
    ((subset_iUnion (fun Y : M.arithmeticInside S => (Y.val : Set X)) ⟨Z,hZ⟩).trans subset_closure)

theorem Coordinates.Variation.optimalHeightBound_of_proper [IrreducibleSpace X] {r : ℕ}
    (V : Variation M r) (hM : M.StableOverAlgebraics) {S : Set X} (hs : IsClosed S)
    (h : ∃ N : ℕ, ∀ Z ∈ optima V.data.e (M.arithmeticInside S), ∀ Y ∈ M.arithmeticInside S,
      Z < Y → V.intrinsicHeight Z ≤ (2+M.chartCost Z)^N) : V.OptimalHeightBound S := by
  obtain ⟨F,hF,hi,hf⟩ := hM.finite_arithmetic_components hs
  obtain ⟨k,hk⟩ := (hF.image V.intrinsicHeight).bddAbove
  obtain ⟨N,hN⟩ := h
  refine ⟨max k N,fun Z hz => ?_⟩
  obtain ⟨Y,hy,hle⟩ := hf Z hz.1
  rcases hle.eq_or_lt with rfl | hlt
  · have hh := (hk (mem_image_of_mem _ hy)).trans (le_max_left k N)
    exact (hh.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (Nat.le_add_right ..) _)
  exact (hN Z hz Y (hi hy) hlt).trans (Nat.pow_le_pow_right (by omega) (le_max_right k N))

end

namespace Legendre.PeriodSquare

local instance : T1Space Plane := M.t1

theorem optimalHeightBound {S : Set Plane} (hs : IsClosed S) : pair.OptimalHeightBound S := by
  apply pair.optimalHeightBound_of_proper stable_plane hs
  obtain ⟨N,hN⟩ := pair_point_height
  refine ⟨N,fun Z hz Y hy hlt => ?_⟩
  have hd := sdim_strictMono smooth_plane.1 hlt
  have ht := hz.2 Y hy hlt
  change pair.data.a Z - sdim Z < pair.data.a Y - sdim Y at ht
  have hr := pair.domain_mono (le_whole Y)
  rw [domain] at hr
  have he : 0 ≤ pair.data.a Z - sdim Z := nonneg_defect Z
  have hd' : 0 ≤ sdim Z := Int.natCast_nonneg _
  obtain ⟨z,hx,hy,rfl⟩ := domain_zero_iff.mp (show pair.data.a Z = 0 by omega)
  exact hN z ⟨hx,hy⟩ hz.1.2

end Legendre.PeriodSquare
end
end ZilberPink
