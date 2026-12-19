import ZilberPink.PropagationTransport
import ZilberPink.NFFinite

/-!
# The induced line variation detects positive period dimension
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section


variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}

theorem Variation.finite_integerPi_iff (V : Variation M r) (hs : M.Smooth) (z : X) :
    (range (V.integerPiMatrices z)).Finite ↔ V.data.p (whole X) = 0 := by
  obtain ⟨R,hR⟩ := V.exists_integral_monodromy_matrices z
  have hi : Injective R := by
    intro u v he
    apply Subtype.ext
    apply RationalChange.eq_of_left_eq
    rw [← hR u,← hR v,he]
  rw [V.integerPiMatrices_range z R hR,V.period_zero_iff_finite_monodromy_smooth hs z]
  constructor
  · intro h
    have hu : (univ : Set (V.monodromyGroup z)).Finite := by
      simpa only [preimage_range] using h.preimage hi.injOn
    letI := finite_univ_iff.mp hu
    exact Set.toFinite _
  intro h
  letI := h.to_subtype
  exact finite_range _

open DirectImage
namespace ProjectiveModel.LineRestriction
variable {A : ModelObj} (R : A.M.LineRestriction) (V : Variation A.M r)

theorem period_pos (hp : 0 < V.data.p (whole A.X)) :
    0 < (R.variation V).data.p (whole (AffineLine.Space R.curve.P)) := by
  by_contra! hn
  let x := R.curve.C.M.value R.curve.w
  have hl := ((R.variation V).finite_integerPi_iff (AffineLine.smooth _) (R.curve.proj.f x)).mpr
    (le_antisymm hn (Int.natCast_nonneg _))
  let T := insertAt (r := r) (K := ℤ) (R.charts.mark x)
  let J := fun g : Arithmetic.Square ℤ r => T * g
  have hj : Injective J := by
    intro a b h
    apply Matrix.ext_iff_mulVec.mpr
    intro w
    apply insertAt_injective (R.charts.mark x)
    simpa only [Matrix.mulVec_mulVec,J,T] using congrArg
      (fun B : Matrix (Fin (R.q*r)) (Fin r) ℤ => B.mulVec w) h
  have h : (range (V.integerPiMatrices (R.curve.f x))).Finite := by
    apply Set.Finite.of_finite_image (f := J) _ hj.injOn
    refine (hl.image (fun g => g * T)).subset ?_
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    obtain ⟨c,rfl⟩ := R.curve.loops_at x a
    have he := R.charts.integral_mark (V.pullback R.curve.regular) x c
    rw [V.integerPiMatrices_pullback] at he
    exact ⟨_,mem_range_self _,he.symm⟩
  exact hp.ne' ((V.finite_integerPi_iff A.smooth _).mp h)

end ProjectiveModel.LineRestriction

end
end ZilberPink.Coordinates
