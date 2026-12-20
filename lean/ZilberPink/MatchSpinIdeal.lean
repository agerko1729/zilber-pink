import ZilberPink.SpinDimensionSplitting
import ZilberPink.SpinLiftForm

/-!
# Rational null vectors in the simple monodromy ideals
-/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

open AffineLine
variable {A : ModelObj} {V : Variation A.M r} {z : A.X} {D : V.MonodromySplit A.smooth z}

open Matrix

/-- Isotropy on each ideal in the lattice marking at the base point.
This is a condition on the rational form, separate from rationality
of the ideal itself. -/
def NullIdeals (D : V.MonodromySplit A.smooth z) : Prop :=
  ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J → ∃ v : Vec D.s, v ∈ D.idealCoordinates J ∧
    v ≠ 0 ∧ (∀ σ : ℂ ≃+* ℂ, σ ∘ v = v) ∧ pairing (D.moving.variation.Q z) v v = 0

theorem NullIdeals.isotropic (h : NullIdeals D) {J : LieIdeal ℂ (D.movingLie ℂ)}
    {L : Permuted.Block D.s} (hj : IsAtom J) (hl : Supported D J L) : Isotropic L.Q := by
  obtain ⟨v,hv,hn,hr,hq⟩ := h J hj
  let u := L.proj.q.mulVec v
  have hg : L.proj.sectionMap.mulVec u = v := hl.fixes hv
  have hh (k : Fin 3) : ∃ t : ℚ, (t:ℂ) = u k := by
    apply rational_of_fixed
    intro σ
    have he : L.proj.q.map σ.toRingHom = L.proj.q := L.proj.rational_q σ
    change σ.toRingHom (L.proj.q.mulVec v k) = _
    rw [σ.toRingHom.map_mulVec,he,show σ.toRingHom ∘ v = v from hr σ]
  choose w hw using hh
  refine ⟨w,?_,?_⟩
  · intro hz
    have hu : u = 0 := by funext k; simp [←hw k,hz]
    rw [hu,mulVec_zero] at hg
    exact hn hg.symm
  apply (Rat.cast_eq_zero (α:=ℂ)).mp
  have he : pairing L.Q u u = 0 := by rw [hl.form z,hg,hq]
  rw [pairing_eq_dotProduct] at he
  change (∑ i, u i * ∑ j, (L.Q i j:ℂ) * u j) = 0 at he
  simpa only [qpair,dotProduct,mulVec,Rat.cast_sum,Rat.cast_mul,hw] using he

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
