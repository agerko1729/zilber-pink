import ZilberPink.LocalLieExp
import ZilberPink.GradingLieNormalizer
import ZilberPink.MHIndex

/-!
# Ideals and connected components of matrix groups

The connected components here use the ordinary complex topology.
Local exponentials propagate containment in a rational group over
the whole identity component.
-/

namespace ZilberPink.Coordinates.RationalGroup

open Set Filter NormedSpace
open scoped Topology Matrix.Norms.Frobenius

variable {r : ℕ} {G H : Set (Mat r)} (hG : RationalGroup G) (hH : RationalGroup H)

include hG hH in
private theorem maps_component_of_exp {F : Mat r → Mat r} (hc : Continuous F) (h₀ : F 1 = 1)
    (hm : ∀ A B, F (A * B) = F A * F B) (he : ∀ X ∈ lie G, F (exp X) ∈ H) :
    MapsTo F (connectedComponentIn G 1) (connectedComponentIn H 1) := by
  let S := connectedComponentIn G 1
  have hS : S ⊆ G := connectedComponentIn_subset _ _
  have h1 : (1 : Mat r) ∈ S := mem_connectedComponentIn hG.one_mem
  obtain ⟨L,_,_,hl⟩ := hG.exists_local_exp
  letI : PreconnectedSpace S := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  have hk : IsLocallyConstant (fun A : S => F A.val ∈ H) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun A => ?_
    obtain ⟨C,hC,hAC,hCA⟩ := hG.inverse_mem A.val (hS A.property)
    have ht : Tendsto (fun B : S => C * B.val) (𝓝 A) (𝓝 1) :=
      hCA ▸ (continuous_const.mul continuous_subtype_val).tendsto A
    filter_upwards [ht.eventually hl] with B hb
    have hd : F (C * B.val) ∈ H := by
      rw [← hb (hG.mul_mem _ hC _ (hS B.property))]
      exact he _ (L _).property
    have hf : F B.val = F A.val * F (C * B.val) := by rw [← hm,← mul_assoc,hAC,one_mul]
    refine propext ⟨fun h => ?_,fun h => hf.symm ▸ hH.mul_mem _ h _ hd⟩
    obtain ⟨T,hT,hD,_⟩ := hH.inverse_mem _ hd
    have h' := hH.mul_mem _ h _ hT
    rwa [hf,mul_assoc,hD,mul_one] at h'
  have hf : F '' S ⊆ H := by
    rintro _ ⟨A,hA,rfl⟩
    exact (hk.apply_eq_of_preconnectedSpace ⟨1,h1⟩ ⟨A,hA⟩).mp (h₀.symm ▸ hH.one_mem)
  exact image_subset_iff.mp ((isPreconnected_connectedComponentIn.image F hc.continuousOn).subset_connectedComponentIn
    ⟨1,h1,h₀⟩ hf)

include hG hH in
theorem component_subset_iff_lie :
    connectedComponentIn G 1 ⊆ connectedComponentIn H 1 ↔ lieSpace hG ≤ lieSpace hH := by
  constructor
  · intro h X hX
    have hc : Continuous (expFlow X) := by unfold expFlow; fun_prop
    have ht : range (expFlow X) ⊆ connectedComponentIn G 1 :=
      (isPreconnected_range hc).subset_connectedComponentIn ⟨0,expFlow_zero X⟩
        (range_subset_iff.mpr (hG.expFlow_mem hX))
    have hm (t : ℝ) : expFlow X t ∈ H := connectedComponentIn_subset _ _ (h (ht (mem_range_self t)))
    have hh := hH.real_deriv_mem_lie (expFlow_zero X) (Eventually.of_forall hm) (expFlow_analytic X)
    have he : (fun i j => deriv (fun u => expFlow X u i j) 0) = X :=
      Matrix.ext fun i j => (expFlow_deriv X i j).deriv
    rwa [he] at hh
  intro h
  exact hG.maps_component_of_exp hH continuous_id rfl (fun _ _ => rfl) fun _ hx => hH.exp_mem (h hx)

include hG in
private theorem maps_component_of_normalizes {T : Mat r} (ht : T ∈ normalizer (lieSpace hG)) :
    MapsTo (fun A => T * A * T⁻¹) (connectedComponentIn G 1) (connectedComponentIn G 1) := by
  have hu := isUnit_iff_ne_zero.mpr ht.1
  refine hG.maps_component_of_exp hG (by fun_prop) (by rw [mul_one,T.mul_nonsing_inv hu]) ?_ ?_
  · intro A B
    simp only [mul_assoc]
    rw [← mul_assoc T⁻¹ T,T.nonsing_inv_mul hu,one_mul]
  intro X hX
  rw [← Matrix.exp_conj T X ((Matrix.isUnit_iff_isUnit_det T).mpr hu)]
  exact hG.exp_mem (ht.2 X hX)

include hG hH in
theorem component_normal_of_ideal (h : lieSpace hG < lieSpace hH)
    (hn : ∀ A ∈ lieSpace hH, ∀ T ∈ lieSpace hG, A * T - T * A ∈ lieSpace hG) :
    connectedComponentIn G 1 ⊂ connectedComponentIn H 1 ∧
      ∀ A ∈ connectedComponentIn H 1, (fun T => A * T * A⁻¹) '' connectedComponentIn G 1 = connectedComponentIn G 1 := by
  refine ⟨lt_of_le_of_ne ((hG.component_subset_iff_lie hH).mpr h.le)
    (fun hg => h.not_ge ((hH.component_subset_iff_lie hG).mp hg.ge)),fun A hA => ?_⟩
  let N := rational_normalizer (GradingLie.rational_lie hG)
  have ha : A ∈ normalizer (lieSpace hG) := connectedComponentIn_subset _ _
    ((hH.component_subset_iff_lie N).mpr (fun _ hx => lie_normalizer_iff.mpr (hn _ hx)) hA)
  have hu := isUnit_iff_ne_zero.mpr ha.1
  refine Subset.antisymm (hG.maps_component_of_normalizes ha).image_subset fun T hT => ?_
  refine ⟨_,hG.maps_component_of_normalizes (inv_mem_normalizer ha) hT,?_⟩
  change A * (A⁻¹ * T * A⁻¹⁻¹) * A⁻¹ = T
  rw [A.nonsing_inv_nonsing_inv hu,← mul_assoc A,← mul_assoc A,A.mul_nonsing_inv hu,
    one_mul,mul_assoc,A.mul_nonsing_inv hu,mul_one]

end ZilberPink.Coordinates.RationalGroup
