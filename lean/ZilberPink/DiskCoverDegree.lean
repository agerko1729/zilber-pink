import ZilberPink.DiskCoverCount
import ZilberPink.DiskCoverMaps

/-!
# Degree of the affine prime above a disk with bounded generic fibers

Only the tuples with the full generic relation ideal over the constants
are counted. One reference fiber suffices when it contains such a tuple.
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Affine
open FunctionField MvPolynomial
variable {n q : ℕ} (E : CoeffField) (P : PrimeChart.Spec q)

variable (π : Fin n → Fin q) [NumberField E]

theorem degree_at [Algebra (K n) (Ext E P)] (h : Projects E P π)
    {v : Vec q} (hv : v ∈ PrimeChart.locus P) (hg : Generic E P v) (s : Finset (Vec q))
    (hs : ∀ y, Generic E P y → y ∘ π = v ∘ π → y ∈ s) :
    FiniteDimensional (K n) (Ext E P) ∧ Module.finrank (K n) (Ext E P) ≤ Module.finrank ℚ E * s.card := by
  obtain ⟨σ,hσ,he⟩ := map_of_generic E P hv hg
  letI : Algebra (K n) ℂ := (σ.comp (algebraMap (K n) (Ext E P))).toAlgebra
  let A := Marked (k:=K n) (constants E P)
  let a : A := ⟨{ __ := σ, commutes' := fun _ => rfl },hσ⟩
  let f : A → Vec q := fun τ => τ.1 ∘ point E P
  have hf (τ : A) : f τ ∈ s := by
    refine hs _ (generic_map E P τ.1.toRingHom τ.2) (funext fun i => ?_)
    change τ.1 (point E P (π i)) = v (π i)
    rw [← h.point,τ.1.commutes,← a.1.commutes,h.point]
    exact congrFun he (π i)
  let g : A → s := fun τ => ⟨f τ,hf τ⟩
  have hi : Function.Injective g := by
    intro u w hw
    have hu := map_ext E P u.1.toRingHom w.1.toRingHom u.2 w.2 (congrArg Subtype.val hw)
    exact Subtype.ext (AlgHom.ext (fun x => RingHom.congr_fun hu x))
  have : Finite A := Finite.of_injective _ hi
  have hc : Nat.card A ≤ s.card := by simpa using Nat.card_le_card_of_injective g hi
  obtain ⟨hF,hL⟩ := degree_of_marked (constants E P) a
  exact ⟨hF,hL.trans (Nat.mul_le_mul_left _ hc)⟩

theorem exists_field {U : Set (Vec n)} (ho : IsOpen U) (hne : U.Nonempty)
    (hl : ∀ z ∈ U, ∃ v ∈ PrimeChart.locus P, v ∘ π = z) (d : ℕ)
    (hc : ∀ z ∈ U, ∃ s : Finset (Vec q), s.card ≤ d ∧ ∀ v, Generic E P v → v ∘ π = z → v ∈ s) :
    ∃ a : Algebra (K n) (Ext E P), letI := a
      Projects E P π ∧ FiniteDimensional (K n) (Ext E P) ∧ Module.finrank (K n) (Ext E P) ≤ Module.finrank ℚ E * d := by
  let i := projection_injective E P π ho hne hl
  letI : Algebra (K n) (Ext E P) := (scalar E P π i).toAlgebra
  have he : Projects E P π := scalar_eq E P π i
  let W := {v : Vec q | v ∘ π ∈ U}
  have hW : IsOpen W := ho.preimage (continuous_pi (fun j => continuous_apply (π j)))
  obtain ⟨t,ht⟩ := hne
  obtain ⟨v,hv,ht'⟩ := hl t ht
  obtain ⟨y,⟨hy,hw⟩,hg⟩ := exists_generic E P hW ⟨v,hv,show v ∘ π ∈ U by rwa [ht']⟩
  obtain ⟨s,hs,hs'⟩ := hc _ hw
  obtain ⟨hd,hf⟩ := degree_at E P π he hy hg s hs'
  exact ⟨inferInstance,he,hd,hf.trans (Nat.mul_le_mul_left _ hs)⟩

end Affine
end FieldCover
end
end ZilberPink.Precision.DiskMoments
