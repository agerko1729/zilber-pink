import ZilberPink.OrbitComponentGerm

/-!
# Components described by equations over the original constants
-/

namespace ZilberPink.SheetReturns

open Coordinates Set Filter Separation Precision.DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q : ℕ} {π : Fin n → Fin q} {b : ℕ}
open MvPolynomial

def ArithmeticPiece (E : CoeffField) (S : Set (Vec q)) : Prop :=
  ∃ I U : Set (Affine.Poly E q), S = {v | (∀ p ∈ I, eval₂ (algebraMap E ℂ) v p = 0) ∧
    ∃ p ∈ U, eval₂ (algebraMap E ℂ) v p ≠ 0}

namespace ArithmeticPiece
variable {E : CoeffField} {S : Set (Vec q)} (h : ArithmeticPiece E S)
    {P : PrimeChart.Spec q} {x y : Vec q}

include h in
theorem presentation (hx : x ∈ S) (he : Affine.ideal E P = localIdeal E S x) :
    (∃ W : Set (Vec q), IsOpen W ∧ S ∩ Affine.Zeros E P = Affine.Zeros E P ∩ W) ∧
    ∀ v, Affine.Generic E P v → v ∈ S ∩ Affine.Zeros E P := by
  obtain ⟨I,U,hS⟩ := h
  let W := {v : Vec q | ∃ p ∈ U, eval₂ (algebraMap E ℂ) v p ≠ 0}
  have ho : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    rintro v ⟨p,hp,hn⟩
    rw [← eval_map] at hn
    exact ((continuous_eval _).continuousAt.eventually_ne hn).mono fun w hw => ⟨p,hp,by rwa [← eval_map]⟩
  have hi (p) (hp : p ∈ I) : p ∈ Affine.ideal E P := by
    rw [he]
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact (hS ▸ hv).1 p hp
  have hw : S ∩ Affine.Zeros E P = Affine.Zeros E P ∩ W := by
    ext v
    constructor
    · exact fun hv => ⟨hv.2,(hS ▸ hv.1).2⟩
    exact fun hv => ⟨hS.symm ▸ ⟨fun p hp => hv.1 p (hi p hp),hv.2⟩,hv.1⟩
  refine ⟨⟨W,ho,hw⟩,fun v hv => ?_⟩
  rw [hw]
  obtain ⟨p,hp,hn⟩ := (hS ▸ hx).2
  exact ⟨Affine.generic_mem E P hv,p,hp,fun h => hn (localIdeal_self E hx (he ▸ (hv p).mp h))⟩

variable [NumberField E]
include h in
theorem ideal_le (hx : x ∈ S) (he : Affine.ideal E P = localIdeal E S x) (hy : y ∈ Affine.Zeros E P) :
    localIdeal E S y ≤ localIdeal E S x := by
  intro p hp
  have hd := mem_closure_iff_frequently.mp (Affine.zeros_subset_closure_generic E P hy)
  have hv : ∀ᶠ v in 𝓝 y, v ∈ S → eval₂ (algebraMap E ℂ) v p = 0 := eventually_nhdsWithin_iff.mp hp
  obtain ⟨v,hg,hv⟩ := (hd.and_eventually hv).exists
  exact he ▸ (hg p).mp (hv ((h.presentation hx he).2 v hg).1)

include h in
theorem ideal_eq (hx : x ∈ S) (he : Affine.ideal E P = localIdeal E S x) (hy : y ∈ S)
    (hp : (localIdeal E S y).IsPrime) (hz : y ∈ Affine.Zeros E P) :
    localIdeal E S y = localIdeal E S x := by
  have h₁ := h.ideal_le hx he hz
  obtain ⟨Q,hQ⟩ := Affine.exists_prime E (localIdeal E S y)
  exact le_antisymm h₁ (h.ideal_le hy hQ fun p hp => localIdeal_self E hx (h₁ (hQ ▸ hp)))

end ArithmeticPiece
end
end ZilberPink.SheetReturns
