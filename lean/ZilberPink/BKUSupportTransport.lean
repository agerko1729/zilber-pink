import ZilberPink.BKUSupportProject

/-!
# Independence of the filtered rank on a flat summand

An element of the generic group carries the transported filtration
to the filtration at the endpoint. It fixes every commuting projector.
-/

namespace ZilberPink.Fuchsian.CurveSymmetry

open Coordinates Set AffineLine Matrix
noncomputable section

variable {r : ℕ} {B T E : Mat r} {U W : Submodule ℂ (Mat r)}

private theorem conjugate_rank_le (a : Fin r → ℤ) (hB : B.det ≠ 0) (ht : T.det ≠ 0)
    (hm : MapsTo (sandwich T T⁻¹) U W) :
    Filtered.rank (parabolicSpace a B) (U.map (sandwich E E)) ≤
      Filtered.rank (parabolicSpace a (T*B)) (W.map (sandwich (T*E*T⁻¹) (T*E*T⁻¹))) := by
  have hu := isUnit_iff_ne_zero.mpr ht
  have hd : (T*B).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero ht hB
  have hl (X : Mat r) : lowerCoordinates a (T*B) (T*X*T⁻¹) = lowerCoordinates a B X := by
    funext ij
    change ((T*B)⁻¹ * (T*X*T⁻¹) * (T*B)) _ _ = (B⁻¹*X*B) _ _
    simp only [Matrix.mul_inv_rev,mul_assoc,nonsing_inv_mul_cancel_left _ _ hu]
  have hmap : (U.map (sandwich E E)).map (lowerCoordinates a B) ≤
      (W.map (sandwich (T*E*T⁻¹) (T*E*T⁻¹))).map (lowerCoordinates a (T*B)) := by
    rintro _ ⟨_,⟨X,hX,rfl⟩,rfl⟩
    refine ⟨_,⟨_,hm hX,rfl⟩,?_⟩
    change lowerCoordinates a (T*B) ((T*E*T⁻¹)*(T*X*T⁻¹)*(T*E*T⁻¹)) = lowerCoordinates a B (E*X*E)
    rw [← conjugation_mul ht E X,← conjugation_mul ht (E*X) E,hl]
  rw [rank_eq_finrank_lowerCoordinates a hB,rank_eq_finrank_lowerCoordinates a hd]
  exact_mod_cast Submodule.finrank_mono hmap

variable {P : Finset ℂ} (V : Variation (model P) r) {x y : Space P}
    (γ : Path ((model P).point x) ((model P).point y)) (hc : ∀ T ∈ V.genericGroup x, Commute E T)

include hc in
theorem commute_transport : ∀ T ∈ V.genericGroup y, Commute ((V.transportChange γ).act E) T := by
  let e := V.transportChange γ
  intro T ht
  have h := V.transport_maps_genericGroup γ.symm ht
  rw [V.transportChange_symm] at h
  have he := congrArg e.act (hc _ h).eq
  change e.act (E * e.reverse.act T) = e.act (e.reverse.act T * E) at he
  rw [e.act_mul,e.act_mul,e.act_reverse] at he
  exact he

include hc in
private theorem supportRank_le_transport : supportRank V x E ≤ supportRank V y ((V.transportChange γ).act E) := by
  let e := V.transportChange γ
  let H := V.rational_genericGroup (smooth P) y
  let F := e.act E
  let B := V.H y y
  have hm : MapsTo (sandwich e.l e.l⁻¹) (lieSpace (V.rational_genericGroup (smooth P) x)) (lieSpace H) := by
    rw [Matrix.inv_eq_right_inv e.lv]
    exact e.maps_lie (V.transport_maps_genericGroup γ)
  have h := conjugate_rank_le (E := E) V.label (V.polarized _ _ (V.covers x)).basis e.det_left_ne_zero hm
  rw [Matrix.inv_eq_right_inv e.lv] at h
  obtain ⟨_,T,hT,hs⟩ := V.transportedFrame_mem_hodgeDomain (smooth P) γ
  have ht := realIdentityGroup_subset hT
  have he : ∀ p, step V.label (e.l * V.H x x) p = step V.label (T * B) p :=
    hs
  rw [parabolicSpace_eq_of_step_eq he] at h
  have hn := H.det_ne ht
  have hu := isUnit_iff_ne_zero.mpr hn
  have h₁ : sandwich T⁻¹ T 1 = 1 := by
    change T⁻¹ * 1 * T = 1
    rw [mul_one,nonsing_inv_mul _ hu]
  have h' : MapsTo (sandwich T⁻¹ (T⁻¹)⁻¹) (lieSpace H) (lieSpace H) := by
    rw [nonsing_inv_nonsing_inv _ hu]
    exact H.sandwich_lie (H.inv_mem ht) ht h₁
  have hd : (T*B).det ≠ 0 := by rw [det_mul]; exact mul_ne_zero hn (V.polarized _ _ (V.covers y)).basis
  have hk := conjugate_rank_le (E := F) V.label hd (H.det_ne (H.inv_mem ht)) h'
  have hf : T⁻¹ * F * T = F := by
    rw [mul_assoc,show F*T=T*F from (commute_transport V γ hc T ht).eq,nonsing_inv_mul_cancel_left _ _ hu]
  rw [nonsing_inv_nonsing_inv _ hu,nonsing_inv_mul_cancel_left _ _ hu,hf] at hk
  exact h.trans hk

include hc in
theorem supportRank_transport : supportRank V y ((V.transportChange γ).act E) = supportRank V x E := by
  have h := supportRank_le_transport V γ.symm (commute_transport V γ hc)
  rw [V.transportChange_symm,show (V.transportChange γ)⁻¹ = (V.transportChange γ).reverse from rfl,
    RationalChange.reverse_act] at h
  exact le_antisymm h (supportRank_le_transport V γ hc)

end
end ZilberPink.Fuchsian.CurveSymmetry
