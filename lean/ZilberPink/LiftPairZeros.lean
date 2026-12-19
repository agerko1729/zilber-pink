import ZilberPink.LiftPairBlock
import ZilberPink.LiftPairTensor
import ZilberPink.PeriodExchangePair
import ZilberPink.ResolutionSelect

/-!
# Equality of two logarithmic period maps modulo integral isometries

The two horizontal pencils use the same polarization and have independent
monodromies. An exchange of summands tests equality in a common marking.
-/

namespace ZilberPink.Coordinates.JointCusp

open Set Function Filter ComplexGerms HalfplaneProduct
open scoped Matrix.Norms.Elementwise Topology
noncomputable section

variable {r d : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H H' : Vec d × Vec 0 → Mat r} {e e' : Fin d → RationalChange r}

open HodgeSum PeriodSymmetry

variable {Γ : Subgroup (RationalChange r)}

/-- Adjoining the coordinate hyperplanes gives an analytic germ at the origin. -/
theorem Pencils.zerosAt_pair (h : Pencils w a Q H (fun i => (e i).l))
    (h' : Pencils w a Q H' (fun i => (e' i).l))
    (he : ∀ i, e i ∈ Γ) (he' : ∀ i, e' i ∈ Γ)
    (hQ : Γ ≤ isometries Q) (hI : ∀ E ∈ Γ, E.integral)
    {R : Vec d → Prop} (hR : ∀ z ∈ upper d, R (down z) ↔
      ∃ E ∈ Γ, ∀ p, E.l.mulVec '' step a (H' (z,0)) p = step a (H (z,0)) p) :
    ZerosAt {t | t ∉ Resolution.toric d ∨ R t} 0 := by
  classical
  by_cases hd : d = 0
  · subst d
    let A : Set (Vec 0) := {t | t ∉ Resolution.toric 0 ∨ R t}
    change ZerosAt A 0
    by_cases h₀ : 0 ∈ A
    · exact ⟨∅,by simp,.of_forall fun x => by
        rw [Subsingleton.elim x 0]
        simp only [h₀]
        simp⟩
    exact ZerosAt.empty.congr (.of_forall fun x => by
        rw [Subsingleton.elim x 0]
        simp only [h₀]
        simp)
  let G := fun x => HodgeSum.block (H x) (H' x)
  let t := fun i => (e i).blockChange (e' i)
  have hh : Pencils w (Fin.append a a) (HodgeSum.block Q Q) G (fun i => (t i).l) := h.block h'
  have hi (i) : (t i).integral := RationalChange.blockChange_integral (hI _ (he i)) (hI _ (he' i))
  let S := exchange '' (Γ : Set (RationalChange r))
  have hS : ∀ E ∈ S, E ∈ isometries (HodgeSum.block Q Q) := by
    rintro _ ⟨u,hu,rfl⟩
    exact exchange_isometry u (hQ hu)
  have hS' : ∀ E ∈ S, E.integral := by
    rintro _ ⟨u,hu,rfl⟩
    exact exchange_integral u (hI _ hu)
  have ht (x : Vec d × Vec 0) (hx : x ∈ region d 0) :
      R (down x.1) ↔ ∃ E ∈ S, Fixes (Fin.append a a) (G x) E := by
    obtain ⟨z,u⟩ := x
    have hu : u = 0 := Subsingleton.elim _ _
    subst u
    rw [hR z hx.1]
    constructor
    · rintro ⟨E,hE,hv⟩
      exact ⟨exchange E,⟨E,hE,rfl⟩,(fixes_exchange E).mpr hv⟩
    rintro ⟨_,⟨E,hE,rfl⟩,hv⟩
    exact ⟨E,hE,(fixes_exchange E).mp hv⟩
  have hA := hh.zerosAt_fixes hi (Nat.pos_of_ne_zero hd) hS hS' (R := fun x => R x.1) ht
  let f := fun z : Vec d => (z,(0:Vec 0))
  have hf : AnalyticAt ℂ f 0 := analyticAt_id.prod analyticAt_const
  refine (hA.preimage hf rfl).congr (.of_forall fun z => ?_)
  change divisor (f z) = 0 ∨ R z ↔ z ∉ Resolution.toric d ∨ R z
  have hz : divisor (f z) ≠ 0 ↔ z ∈ Resolution.toric d := divisor_ne
  rw [← hz,not_ne_iff]

end
end ZilberPink.Coordinates.JointCusp
