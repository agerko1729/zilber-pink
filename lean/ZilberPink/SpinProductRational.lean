import ZilberPink.SpinProductIdeal

/-! A rational direct summand carries the fields of definition and dimensions of its ideal coordinates. -/

namespace ZilberPink.Fuchsian.SpinSquare.Product

open Dimension Matrix Module Coordinates Set Function
noncomputable section

variable {A B : ModelObj} {r s : ℕ} {V : Variation A.M r} {W : Variation B.M s} {x : A.X} {y : B.X}
    {D : V.MonodromySplit A.smooth x} {E : W.MonodromySplit B.smooth y}

private theorem matrix_conjugate {t : ℕ} (I : IntegralEmbedding (r*r) t) (σ : ℂ ≃+* ℂ) (v : Vec t) :
    I.asMatrix ℂ (σ ∘ v) = (I.asMatrix ℂ v).map σ := by
  ext i j
  change (∑ k, (I.entry (Segre.index i j) k : ℂ) * σ (v k)) =
    σ (∑ k, (I.entry (Segre.index i j) k : ℂ) * v k)
  simp only [map_sum,map_mul,map_intCast]

namespace Axis
variable (F : Axis D E)

def coords : Vec D.s →ₗ[ℂ] Vec E.s :=
  (E.movingLieEquiv ℂ).symm.toLinearMap.comp (F.hom.toLinearMap.comp (D.movingLieEquiv ℂ).toLinearMap)

theorem coords_eq (v : Vec D.s) : E.movingLieEquiv ℂ (F.coords v) = F.hom (D.movingLieEquiv ℂ v) :=
  (E.movingLieEquiv ℂ).apply_symm_apply _

theorem coords_inj : Injective F.coords :=
  (E.movingLieEquiv ℂ).symm.injective.comp (F.injective.comp (D.movingLieEquiv ℂ).injective)

theorem coords_rat (σ : ℂ ≃+* ℂ) (v : Vec D.s) : F.coords (σ ∘ v) = σ ∘ F.coords v := by
  have he (v : Vec D.s) : E.E.asMatrix ℂ (F.coords v) = F.l (D.E.asMatrix ℂ v) :=
    congrArg Subtype.val (F.coords_eq v)
  apply (E.E.left_asMatrix ℂ).injective
  rw [he,matrix_conjugate,matrix_conjugate,he,F.rational]

theorem push_coordinates (I : LieIdeal ℂ (D.movingLie ℂ)) :
    E.idealCoordinates (F.push I) = (D.idealCoordinates I).map F.coords := by
  apply le_antisymm
  · rintro u ⟨v,hv,he⟩
    obtain ⟨x,rfl⟩ := (D.movingLieEquiv ℂ).surjective v
    exact ⟨x,hv,(E.movingLieEquiv ℂ).injective ((F.coords_eq x).trans he)⟩
  rintro _ ⟨v,hv,rfl⟩
  exact ⟨D.movingLieEquiv ℂ v,hv,(F.coords_eq v).symm⟩

theorem ternary_of_le (h : TernaryIdeals D) {J : LieIdeal ℂ (E.movingLie ℂ)} (hJ : IsAtom J)
    (hle : J ≤ F.push ⊤) : finrank ℂ (E.idealCoordinates J) = 3 ∧ Permuted.Defined (E.idealCoordinates J) := by
  obtain ⟨I,hi,rfl⟩ := F.exists_atom hJ hle
  rw [F.push_coordinates]
  obtain ⟨hd,hq⟩ := h I hi
  constructor
  · have he := LinearMap.finrank_range_of_inj (f:=F.coords.domRestrict (D.idealCoordinates I))
      (F.coords_inj.comp Subtype.val_injective)
    rw [LinearMap.range_domRestrict] at he
    exact he.trans hd
  rintro σ _ ⟨v,hv,rfl⟩
  exact ⟨_,hq σ v hv,F.coords_rat σ v⟩

end Axis

theorem ternary_of_axes {C : ModelObj} {t : ℕ} {U : Variation C.M t} {z : C.X}
    {K : U.MonodromySplit C.smooth z} (F : Axis D K) (G : Axis E K)
    (h : F.push ⊤ ⊔ G.push ⊤ = ⊤) (hd : TernaryIdeals D) (he : TernaryIdeals E) : TernaryIdeals K := by
  letI := K.isSemisimple_movingLie ℂ
  intro J hJ
  by_cases hf : J ≤ F.push ⊤
  · exact F.ternary_of_le hd hJ hf
  apply G.ternary_of_le he hJ
  have hh := (hJ.not_le_iff_disjoint.mp hf).eq_bot
  calc
    J = J ⊓ (F.push ⊤ ⊔ G.push ⊤) := by rw [h,inf_top_eq]
    _ = J ⊓ G.push ⊤ := by rw [inf_sup_left,hh,bot_sup_eq]
    _ ≤ _ := inf_le_right

end
end ZilberPink.Fuchsian.SpinSquare.Product
