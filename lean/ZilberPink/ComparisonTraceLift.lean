import ZilberPink.ComparisonTraceOpen

/-!
# Lie surjectivity for dominant homomorphisms of rational groups

Neither group needs to be connected. Select a principal open
part of the target with prime vanishing ideal, and then a
prime source subset dominating that part. The generic lift
is centered over the open part. Translation gives a local
section at the identity.
-/

namespace ZilberPink.Coordinates.RegularHom

open Set Filter MatrixWords
open scoped Topology Matrix.Norms.Elementwise

variable {r s : ℕ} {G : Set (Mat r)} {H : Set (Mat s)} {F : Mat r → Mat s}
    (hF : RegularHom G F) (hG : RationalGroup G) (hH : RationalGroup H)
    (hm : MapsTo F G H) (hd : H ⊆ affine (F '' G))

include hF hG hH hm hd

theorem exists_local_lift_of_dominant :
    ∃ L : Mat s → Mat r, AnalyticAt ℂ L 1 ∧ L 1 = 1 ∧
      ∀ᶠ B in 𝓝 1, B ∈ H → L B ∈ G ∧ F (L B) = B := by
  obtain ⟨q,hq⟩ := exists_prime_open ⟨1,hH.one_mem⟩
  obtain ⟨S,hS,hp,hs⟩ := exists_dominant_prime_subset hq (dominant_open hd q)
  obtain ⟨A,hA',f,hf,hf₀,he⟩ := hF.exists_generic_lift_mem hG (fun _ h => (hS h).1) hp
  obtain ⟨hA,hn⟩ := hS hA'
  have hq' := (continuous_eval_matrix q).continuousAt.eventually_ne hn
  obtain ⟨B,hB,_,hBA⟩ := hG.inverse_mem A hA
  let g := fun T => F A * T
  let L := fun T => B * f (g T)
  have hg : AnalyticAt ℂ g 1 := (LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ (F A))).analyticAt _
  have hg₀ : g 1 = F A := mul_one _
  have hL : AnalyticAt ℂ L 1 := ((LinearMap.toContinuousLinearMap (LinearMap.mulLeft ℂ B)).analyticAt _).comp
    (hf.comp_of_eq hg hg₀)
  refine ⟨L,hL,by simp only [L,hg₀,hf₀,hBA],?_⟩
  have ht : Tendsto g (𝓝 1) (𝓝 (F A)) := by simpa only [hg₀] using hg.continuousAt.tendsto
  filter_upwards [ht.eventually he,ht.eventually hq'] with T h h' hT
  obtain ⟨hu,heq⟩ := h (hs ⟨hH.mul_mem _ (hm hA) _ hT,h'⟩)
  refine ⟨hG.mul_mem _ hB _ hu,?_⟩
  change F (B * f (g T)) = T
  rw [hF.mul B hB _ hu,heq,show g T = F A * T from rfl,← mul_assoc,← hF.mul B hB A hA,hBA,hF.one,one_mul]

theorem map_lieSpace_of_dominant :
    (lieSpace hG).map (fderiv ℂ F 1).toLinearMap = lieSpace hH := by
  obtain ⟨_,hL,h₀,he⟩ := hF.exists_local_lift_of_dominant hG hH hm hd
  exact SetLike.coe_injective (Subset.antisymm (image_subset_iff.mpr (hF.maps_lie_of_mapsTo hm))
    (hF.surjOn_lie_of_local_lift hL h₀ he))

end ZilberPink.Coordinates.RegularHom
