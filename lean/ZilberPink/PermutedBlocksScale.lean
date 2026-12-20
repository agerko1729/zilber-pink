import ZilberPink.PermutedBlocksGalois
import ZilberPink.ComplexRational

/-!
# Normalizing a signed projector by a real quadratic irrational
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

variable {D J} {A : Mat D.s}

theorem Signs.real (h : Signs D J A) (hs : D.s = 6) (hj : IsAtom J) :
    A.map (starRingAut (R := ℂ)) = A := by
  let σ := starRingAut (R := ℂ)
  have hm (v : Vec D.s) : (A.map σ).mulVec v = star (A.mulVec (star v)) := by
    have he := map_apply_vec σ A (star v)
    change (A.map σ).mulVec (star (star v)) = star (A.mulVec (star v)) at he
    rwa [star_star] at he
  apply ext_ideal D J
  · intro u hu
    rw [hm,h.1 _ (atom_real D J hj hu),h.1 _ hu,star_star]
  intro u hu
  rw [hm,h.2 _ (atom_real D J.killingCompl (compl_atom D J hs hj) hu),h.2 _ hu,star_neg,star_star]

/-- The same quadratic multiplier clears the irrationality at every entry. -/
structure Scale (A : Mat r) where
  c : ℂ
  d : ℚ
  positive : 0 < d
  nonsquare : ∀ q : ℚ, q^2 ≠ d
  sq : c^2 = (d : ℂ)
  fixed : ∀ σ : ℂ ≃+* ℂ, (c • A).map σ = c • A

theorem Signs.scale (h : Signs D J A) (hs : D.s = 6) (hj : IsAtom J)
    (hn : ¬ Defined (D.idealCoordinates J)) : Nonempty (Scale A) := by
  have hi : ∃ i j, ∀ q : ℚ, (q : ℂ) ≠ A i j := by
    by_contra! hr
    apply hn
    intro σ
    apply h.takes
    ext i j
    obtain ⟨q,hq⟩ := hr i j
    change σ (A i j) = A i j
    rw [←hq,map_ratCast]
  obtain ⟨i,j,hij⟩ := hi
  let c := A i j
  have hc : c ≠ 0 := by simpa using (hij 0).symm
  have hc' : (starRingEnd ℂ) c = c := congrArg (fun M => M i j) (h.real hs hj)
  have hh (σ : ℂ ≃+* ℂ) (k l) : σ (c * A k l) = c * A k l := by
    rw [map_mul]
    change (A.map σ) i j * (A.map σ) k l = A i j * A k l
    rcases h.map_sign hs hj σ with he|he
    · rw [he]
    rw [he,Matrix.neg_apply,Matrix.neg_apply,neg_mul_neg]
  obtain ⟨d,hd⟩ := rational_of_fixed (fun σ => hh σ i j)
  have he : c^2 = (d : ℂ) := (pow_two c).trans hd.symm
  have hp : 0 < d := by
    have hre := Complex.conj_eq_iff_im.mp hc'
    have hb : c.re ≠ 0 := by
      intro h'
      exact hc (Complex.ext h' hre)
    have hd' : (d : ℝ) = c.re^2 := by
      simpa only [pow_two,Complex.mul_re,hre,zero_mul,sub_zero,Complex.ratCast_re] using
        congrArg Complex.re he.symm
    exact_mod_cast (hd'.symm ▸ sq_pos_of_ne_zero hb : (0 : ℝ) < d)
  have hn' (q : ℚ) (hq : q^2 = d) : False := by
    have he' : c^2 = (q:ℂ)^2 := by rw [he,←hq,Rat.cast_pow]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he' with ha|ha
    · exact hij q ha.symm
    exact hij (-q) (by rw [Rat.cast_neg]; exact ha.symm)
  exact ⟨⟨c,d,hp,hn',he,fun σ => Matrix.ext fun k l => hh σ k l⟩⟩

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
