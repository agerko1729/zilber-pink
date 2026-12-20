import ZilberPink.ComparisonImagesHeight
import ZilberPink.ComparisonCostConclusion
import ZilberPink.SmoothMarkedDescent
import ZilberPink.AATComparison
import ZilberPink.HCComposition

/-!
# Short bases in a single reference polarization

On a neighborhood the relation between the coordinate bound and
intrinsic height is uniform across subvarieties. The point where
the basis is requested can be anywhere in the subvariety, as long
as its point group has maximal dimension there.
-/

namespace ZilberPink.Coordinates

open Set Tensor IntegralImages
noncomputable section

variable {r : ℕ}

theorem RationalChange.basisHeight_map (e : RationalChange r) (w : ℤ) (a : Fin r → ℤ) (m k : ℕ) :
    ∃ N : ℕ, ∀ {Q P B}, Polarized w a Q B → Polarized w a P (e.l * B) →
      basisHeight w a (e.l * B) m k ≤ (2+pointBasisHeight w a B)^N := by
  let f := MTQuotient.ofChange e
  obtain ⟨N,hN⟩ := IntegralImages.basisHeight_map f.l w a m k
  refine ⟨N,fun {Q P B} hB hB' => hN hB hB' ?_⟩
  have h : f.Compatible w a B a (e.l * B) := by
    intro t _
    change e.l * _ = _ * e.l
    simp only [torusOperator,Matrix.mul_inv_rev,Matrix.inv_eq_right_inv e.lv,mul_assoc,e.vl,mul_one]
  exact SetLike.coe_injective (h.image_lie hB.basis hB'.basis)

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

theorem near_reference_bases (hs : M.Smooth) (z x : X) :
    ∃ N : ℕ → ℕ → ℕ, M.Near x (fun u => ∀ Z : Subvariety X, u ∈ (Z : Set X) →
      ∀ v ∈ (Z : Set X), V.dimPointLie v = V.data.g Z →
        V.MarkedBasisBound (V.Q z) v (fun m k => (2+V.intrinsicHeight Z)^N m k)) := by
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let e := V.transportChange γ
  choose a ha using fun m k => e.basisHeight_map V.weight V.label m k
  obtain ⟨c,hc⟩ := V.near_intrinsicHeight hs (V.covers x)
  refine ⟨fun m k => (c+2)*a m k,((V.openPatch x x (V.covers x)).and hc).mono ?_⟩
  rintro u ⟨hi,h⟩ Z hu v hv hm
  obtain ⟨y,hy,hiy,_,hg,hg',_,_⟩ := V.exists_max_group_near_smooth hs hu hi (V.openPatch x u hi)
  let f := V.transition hiy (V.covers y)
  have hf := V.transition_integral hiy (V.covers y)
  have hi' := V.isometry x y y hiy (V.covers y)
  have he : f.act '' V.markedGroup y y = V.markedGroup x y := f.pointGroup_eq (V.compatibility x y y hiy (V.covers y))
  let B := f.l * V.H y y
  have hB : Polarized V.weight V.label (V.Q x) B :=
    (V.polarized y y (V.covers y)).of_rational_isometry (V.polarized x y hiy) f hi'
  have hB' := hB.of_rational_isometry (V.polarized z z (V.covers z)) e (V.transportChange_isometry γ)
  have ht := (h Z y hy hg' f hf hi' (hg.trans he.ge)).1
  have hb : V.MarkedBasisBound (V.Q z) y (fun m k => (2+V.intrinsicHeight Z)^((c+2)*a m k)) := by
    refine ⟨e*f,RationalChange.integral_comp (V.transportChange_integral γ) hf,?_,?_⟩
    · intro p q
      rw [RationalChange.mul_l,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
      exact (V.transportChange_isometry γ _ _).trans (hi' p q)
    rw [RationalChange.mul_l,mul_assoc]
    refine ⟨hB',fun m k => ?_⟩
    have hr : basisHeight V.weight V.label (e.l * B) m k ≤ (2+V.intrinsicHeight Z)^((c+2)*a m k) := by
      rw [pow_mul]
      exact (ha m k hB hB').trans (Nat.pow_le_pow_left ((Nat.add_le_add_left ht 2).trans (add_mul_le c _)) _)
    have hh := basisHeight_spec V.weight V.label (e.l * B) m k
    exact ⟨hh.1.trans hr,fun j hj p => (hh.2 j hj p).mono hr⟩
  exact hb.transfer hs hy hv hg' hm

end Variation
end
end ZilberPink.Coordinates
