import ZilberPink.DiskMeasureHeight
import ZilberPink.AffineDensity
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Algebraically generic points in a prescribed part of the prime locus
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Affine
open FunctionField MvPolynomial
variable {n q : ℕ} (E : CoeffField) (P : PrimeChart.Spec q)

abbrev Poly (E : CoeffField) (q : ℕ) := MvPolynomial (Fin q) E
def ideal : Ideal (Poly E q) := P.asIdeal.comap (map (algebraMap E ℂ))

instance : (ideal E P).IsPrime := P.isPrime.comap _

def Generic (v : Vec q) : Prop := ∀ p, eval₂ (algebraMap E ℂ) v p = 0 ↔ p ∈ ideal E P

theorem isClosed_locus : IsClosed (PrimeChart.locus P) := by
  unfold PrimeChart.locus
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun f => isClosed_iInter fun _ => isClosed_eq (continuous_eval f) continuous_const

theorem eval_ideal {v : Vec q} (hv : v ∈ PrimeChart.locus P) {p : Poly E q} (hp : p ∈ ideal E P) :
    eval₂ (algebraMap E ℂ) v p = 0 := by
  rw [eval₂_eq_eval_map]
  exact hv _ hp

open Cardinal Set Topology in
theorem exists_generic [NumberField E] {W : Set (Vec q)} (ho : IsOpen W)
    (hne : (PrimeChart.locus P ∩ W).Nonempty) : ∃ v ∈ PrimeChart.locus P ∩ W, Generic E P v := by
  have : Countable E := (Module.finBasis ℚ E).equivFun.injective.countable
  have : Countable (Poly E q) := mk_le_aleph0_iff.mp
    (MvPolynomial.cardinalMk_le_max.trans (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  let A := PrimeChart.locus P
  have : LocallyCompactSpace A := (isClosed_locus P).locallyCompactSpace
  let J := {p : Poly E q // p ∉ ideal E P}
  let V := fun p : J => {v : A | eval v.val (map (algebraMap E ℂ) p.val) ≠ 0}
  have hh (p : J) : IsOpen (V p) :=
    isOpen_ne_fun ((continuous_eval _).comp continuous_subtype_val) continuous_const
  have hd (p : J) : Dense (V p) := by
    intro v
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    exact mem_closure_iff_frequently.mpr ((PrimeChart.frequently_mem_locus_ne P v.property p.property).mono
      (fun y hy => ⟨⟨y,hy.1⟩,hy.2,rfl⟩))
  obtain ⟨u,hu,hu'⟩ := hne
  have hW : ((Subtype.val : A → Vec q) ⁻¹' W).Nonempty := ⟨⟨u,hu⟩,hu'⟩
  obtain ⟨v,hv,hw⟩ := (dense_iInter_of_isOpen hh hd).exists_mem_open (ho.preimage continuous_subtype_val) hW
  refine ⟨v.val,⟨v.property,hw⟩,fun p => ⟨fun he => ?_,eval_ideal E P v.property⟩⟩
  by_contra hn
  exact (mem_iInter.mp hv ⟨p,hn⟩) (by rwa [eval₂_eq_eval_map] at he)

end Affine
end FieldCover
end
end ZilberPink.Precision.DiskMoments
