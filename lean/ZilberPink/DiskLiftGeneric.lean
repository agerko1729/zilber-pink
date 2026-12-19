import ZilberPink.DiskLiftEmbeddings
import Mathlib.RingTheory.Localization.Integral

/-!
# Points over generic coordinates lift to the whole extension field

Algebraicity suffices. No properness or integrality assumption on the
affine cover over the chosen chart is required.
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace FieldCover

variable {k L H : Type} [Field k] [Field L] [Algebra k L]

variable {R B : Type} [CommRing R] [IsDomain R] [CommRing B] [IsDomain B]
    [Algebra R k] [IsFractionRing R k] [Algebra B L] [IsFractionRing B L]
    [Algebra R B] [Algebra R L] [IsScalarTower R k L] [IsScalarTower R B L]
    [Field H] [Algebra.IsAlgebraic k L]

theorem exists_embedding (φ : k →+* H) (ψ : B →+* H)
    (h : ∀ a : R, ψ (algebraMap R B a) = φ (algebraMap R k a)) :
    ∃ σ : L →+* H, (∀ x, σ (algebraMap k L x) = φ x) ∧ ∀ b, σ (algebraMap B L b) = ψ b := by
  have hi : Function.Injective ψ := by
    refine (injective_iff_map_eq_zero _).mpr fun b hb => ?_
    by_contra hn
    have he : IsAlgebraic R (algebraMap B L b) :=
      (IsFractionRing.isAlgebraic_iff R k L).mpr (Algebra.IsAlgebraic.isAlgebraic _)
    have he' : IsAlgebraic R b := (isAlgebraic_algebraMap_iff (IsFractionRing.injective B L)).mp he
    obtain ⟨a,ha,hb'⟩ := he'.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hn)
    have hv := map_dvd ψ hb'
    rw [hb,h,zero_dvd_iff] at hv
    exact ha (IsFractionRing.injective R k (φ.injective (by simpa using hv)))
  let σ : L →+* H := IsFractionRing.lift hi
  have he b : σ (algebraMap B L b) = ψ b := IsFractionRing.lift_algebraMap hi b
  have hm : σ.comp (algebraMap k L) = φ := by
    apply IsFractionRing.ringHom_ext (A:=R)
    intro a
    rw [RingHom.comp_apply,← IsScalarTower.algebraMap_apply R k L,IsScalarTower.algebraMap_apply R B L,he,h]
  exact ⟨σ,DFunLike.congr_fun hm,he⟩

theorem Above.hits {φ : k →+* H} (A : Above L φ) (ψ : B →+* H)
    (h : ∀ a : R, ψ (algebraMap R B a) = φ (algebraMap R k a)) :
    ∃ i, ∀ b, A.map i (algebraMap B L b) = ψ b := by
  obtain ⟨σ,hσ,hs⟩ := exists_embedding (L:=L) φ ψ h
  obtain ⟨i,hi⟩ := A.covers σ hσ
  exact ⟨i,by rwa [hi]⟩

end FieldCover
end
end ZilberPink.Precision.DiskMoments
