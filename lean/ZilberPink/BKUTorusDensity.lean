import ZilberPink.BKUTorusProduct
import ZilberPink.ARRegularHom
import ZilberPink.MRSpan
import ZilberPink.YRRational
import ZilberPink.EARecover

/-!
# Rational points at orbit rank zero

The closure of the rational points is a rational algebraic
group. It contains the Hodge torus by interpolation of the
products over the conjugate gradings. Minimality gives equality.
-/

namespace ZilberPink.Coordinates

open Set MatrixWords RankZeroTorus
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {B T U : Mat r} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem RankZeroTorus.commute_of_mem_closure {S : Set (Mat r)}
    (h : ∀ A ∈ S, Commute T A) (hu : U ∈ frameClosure S) : Commute T U := by
  have he : Submodule.span ℂ S ≤ (GradeProjection.bracket T).ker :=
    Submodule.span_le.mpr (fun A hA => sub_eq_zero.mpr (h A hA).eq)
  exact sub_eq_zero.mp (he (affine_mem_span hu.2))

namespace Polarized

variable (hB : Polarized w a Q B)
    (h₀ : Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) = 0)
include hB h₀

theorem frameClosure_rationalCentral :
    frameClosure (rationalCentral w a B) = pointGroup w a B := by
  let G := rational_pointGroup w a B hB.basis
  let S := rationalCentral w a B
  have hle : S ⊆ pointGroup w a B := fun _ h => h.1
  have ho : 1 ∈ S := ⟨G.one_mem,Commute.one_right _,1,rfl⟩
  have hm : ∀ X ∈ S, ∀ Y ∈ S, X * Y ∈ S := by
    rintro _ ⟨hx,hc,e,rfl⟩ _ ⟨hy,hd,f,rfl⟩
    exact ⟨G.mul_mem _ hx _ hy,hc.mul_right hd,e*f,rfl⟩
  have hs : ∀ (σ : ℂ ≃+* ℂ) X, X ∈ S → X.map σ ∈ S := by
    rintro σ _ ⟨hx,hc,e,rfl⟩
    rw [e.map_l_aut]
    exact ⟨hx,hc,e,rfl⟩
  have hS : RationalGroup (frameClosure S) := RegularHom.rational_closure ho hm hs
  refine Subset.antisymm (fun _ h => G.mem_of_affine (affine_mono hle h.2) h.1)
    (pointGroup_le w a B hS ?_)
  refine (hodgeTorus_le_splitTorus w a B hB.basis).trans ?_
  rintro _ ⟨u,v,hu,hv,rfl⟩
  exact split_mem_closure hB h₀ hu hv

theorem commute_grade_pointGroup_of_rank_zero (hT : T ∈ pointGroup w a B) :
    Commute (grade w a B) T := by
  rw [←hB.frameClosure_rationalCentral h₀] at hT
  exact commute_of_mem_closure (fun _ h => h.2.1) hT

/-- Zariski closure inside GL, using all complex polynomial equations. -/
theorem frameClosure_rational_pointGroup :
    frameClosure {T ∈ pointGroup w a B | ∃ e : RationalChange r, e.l = T} = pointGroup w a B := by
  have he : {T ∈ pointGroup w a B | ∃ e : RationalChange r, e.l = T} = rationalCentral w a B := by
    ext T
    exact ⟨fun h => ⟨h.1,hB.commute_grade_pointGroup_of_rank_zero h₀ h.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
  rw [he,hB.frameClosure_rationalCentral h₀]

theorem commute_pointGroup_of_rank_zero (hT : T ∈ pointGroup w a B) (hU : U ∈ pointGroup w a B) :
    Commute T U := by
  rw [←hB.frameClosure_rationalCentral h₀] at hU
  refine commute_of_mem_closure ?_ hU
  rintro _ ⟨_,hc,e,rfl⟩
  exact e.commute_pointGroup_of_parabolic hB (EndHodge.parabolic_of_commute_grade hB.basis _ hc.eq.symm) hT

end Polarized
end
end ZilberPink.Coordinates
