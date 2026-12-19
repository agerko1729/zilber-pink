import ZilberPink.RiemannMomentCoordinates
import ZilberPink.RiemannMomentTransfer
import ZilberPink.RiemannArithmeticModel

/-!
# Equations for the full image commute with all field automorphisms
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Moments
open Coordinates
variable {n d m : ℕ}

variable {P : Finset ℂ} (a : Base d n m P)

def locus : Set (Vec (n+1)) := {v | v 0 ∉ P ∧ Satisfies a.val (v 0) (Fin.tail v)}

variable {Ω : Type} [TopologicalSpace Ω] {π : Ω → punctured P} (S : Sheets π)
    (e : Ω ≃ₜ (plane a).Total) (he : ∀ x, (plane a).proj (e x) = π x)

theorem range_pos : range (coordinates a S e he).pos = locus a := by
  ext v
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨(π x).property,?_⟩
    change Satisfies a.val (π x).val ((plane a).v (e x))
    rw [← he]
    exact (e x).property
  rintro ⟨hz,hv⟩
  let y : (plane a).Total := ⟨(⟨v 0,hz⟩,Fin.tail v),hv⟩
  obtain ⟨x,hx⟩ := e.surjective y
  refine ⟨x,?_⟩
  change Fin.cons (π x).val ((plane a).v (e x)) = v
  rw [← he,hx]
  exact Fin.cons_self_tail v

variable (σ : ℂ ≃+* ℂ) {Q : Finset ℂ} (hσ : ∀ z, z ∈ P ↔ σ z ∈ Q)

def transform : Base d n m Q := ⟨σ ∘ a.val,good_transform σ hσ a.property⟩

theorem transform_satisfies (u : Vec n) (t : ℂ) :
    Satisfies (σ ∘ a.val) (σ t) (σ ∘ u) ↔ Satisfies a.val t u := by
  have h (b : Entry n) (w : ℂ) : value (σ ∘ a.val) b (σ t) (σ w) = σ (value a.val b t w) :=
    (map_value σ.toRingHom _ _ _ _).symm
  unfold Satisfies
  simp only [Function.comp_apply,h,← map_mul,map_eq_zero,σ.injective.eq_iff]

theorem transform_locus :
    (fun v => σ ∘ v) '' locus a = locus (transform a σ hσ) := by
  have h (x : Vec (n+1)) : σ ∘ x ∈ locus (transform a σ hσ) ↔ x ∈ locus a :=
    and_congr (not_congr (hσ _).symm) (transform_satisfies a σ (Fin.tail x) (x 0))
  ext x
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (h v).mpr hv
  intro hx
  let v := σ.symm ∘ x
  have hv : σ ∘ v = x := funext fun _ => σ.apply_symm_apply _
  exact ⟨v,(h v).mp (hv.symm ▸ hx),hv⟩

include hσ in
theorem conjugate [T2Space Ω] :
    ∃ N : Model Q n, (Model.of (coordinates a S e he)).Conjugate σ N := by
  let b := transform a σ hσ
  let f := Homeomorph.refl (plane b).Total
  let C := coordinates b (sheets b) f (fun _ => rfl)
  refine ⟨Model.of C,?_⟩
  change (fun v => σ ∘ v) '' range (coordinates a S e he).pos = range C.pos
  rw [range_pos]
  exact (transform_locus a σ hσ).trans (range_pos b (sheets b) f _).symm

end Moments

end
end ZilberPink.RiemannCover
