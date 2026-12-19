import ZilberPink.HolomorphicSections

/-!
# Equality and invertibility in the analytic stalks
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace AnalyticFunctions

variable {B : TopCat.{0}} (H : AnalyticFunctions B) {U V : Opens B} {x : B}

abbrev germ (hx : x ∈ U) : H.sections U →+* H.presheaf.stalk x :=
  (H.presheaf.germ U x hx).hom

theorem germ_iff (hx : x ∈ U) (hy : x ∈ V) (f : H.sections U) (g : H.sections V) :
    H.germ hx f = H.germ hy g ↔
      ∀ᶠ y in 𝓝 x, ∃ hu : y ∈ U, ∃ hv : y ∈ V, f.1 ⟨y,hu⟩ = g.1 ⟨y,hv⟩ := by
  constructor
  · intro h
    obtain ⟨W,hw,i,j,he⟩ := H.presheaf.germ_eq x hx hy f g h
    filter_upwards [W.isOpen.mem_nhds hw] with y h
    exact ⟨i.le h,j.le h,congrArg (fun u : H.sections W => u.1 ⟨y,h⟩) he⟩
  intro he
  obtain ⟨S,hS,ho,hs⟩ := mem_nhds_iff.mp he
  let W : Opens B := ⟨S,ho⟩
  let i : W ⟶ U := homOfLE fun _ h => (hS h).choose
  let j : W ⟶ V := homOfLE fun _ h => (hS h).choose_spec.choose
  apply H.presheaf.germ_ext W hs i j
  exact Subtype.ext (funext fun y : W => (hS y.property).choose_spec.choose_spec)

theorem nontrivial_stalk (x : B) : Nontrivial (H.presheaf.stalk x) := by
  refine ⟨⟨0,1,fun h => ?_⟩⟩
  have hx : x ∈ (⊤ : Opens B) := mem_univ _
  have he : H.germ hx 0 = H.germ hx 1 := by rw [map_zero,map_one,h]
  obtain ⟨_,_,hh⟩ := ((H.germ_iff hx hx 0 1).mp he).self_of_nhds
  exact zero_ne_one (show (0:ℂ) = 1 from hh)

theorem germ_isUnit (hx : x ∈ U) (f : H.sections U) (hn : f.1 ⟨x,hx⟩ ≠ 0) :
    IsUnit (H.germ hx f) := by
  obtain ⟨v,hv,he⟩ := f.2 ⟨x,hx⟩
  have hh : v x ≠ 0 := (he.self_of_nhds hx).symm.trans_ne hn
  obtain ⟨V,hy,hi⟩ := (H.test_iff_sections _).mp (H.inv hv hh)
  let W := U ⊓ V
  have hw : x ∈ W := ⟨hx,hy⟩
  let i : W ⟶ U := homOfLE inf_le_left
  let j : W ⟶ V := homOfLE inf_le_right
  let F : H.sections W := H.presheaf.map i.op f
  let G : H.sections W := H.presheaf.map j.op ⟨_,hi⟩
  have hF : H.germ hw F = H.germ hx f := H.presheaf.germ_res_apply i x hw f
  rw [← hF]
  apply IsUnit.of_mul_eq_one (H.germ hw G)
  rw [← map_mul,← map_one (H.germ hw)]
  apply (H.germ_iff hw hw _ 1).mpr
  filter_upwards [W.isOpen.mem_nhds hw,he,(H.continuousAt hv).eventually_ne hh] with y hy h hn
  refine ⟨hy,hy,?_⟩
  change f.val ⟨y,hy.1⟩ * (v y)⁻¹ = 1
  rw [h hy.1,mul_inv_cancel₀ hn]

end AnalyticFunctions
end
end ZilberPink.Coordinates
