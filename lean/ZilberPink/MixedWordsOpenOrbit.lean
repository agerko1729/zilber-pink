import ZilberPink.AdjointMeridianCountable

/-!
# A local countability test for the orbit of a continuous character
-/

namespace ZilberPink.Fuchsian.MixedWords

open Set Filter Coordinates Arithmetic Trace
open scoped Topology
noncomputable section

variable {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B] [CompactSpace B]

theorem eventually_eq_of_finite {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {f : X → Y} (hf : Continuous f) (h : (range f).Finite) (x : X) :
    ∀ᶠ y in 𝓝 x, f y = f x := by
  have hc : IsClosed (range f \ {f x}) := (h.subset diff_subset).isClosed
  have hu : (range f \ {f x})ᶜ ∈ 𝓝 (f x) := hc.isOpen_compl.mem_nhds (by simp)
  filter_upwards [(hf.tendsto x).eventually hu] with y hy
  exact by_contra fun hn => hy ⟨mem_range_self y,hn⟩

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m r : ℕ}
    {M : ProjectiveModel X m} (V : Variation M r) (hs : M.Smooth) {x : X}
    (α : B →* MulAut (M.LoopCompletion x))

include hs in
theorem finite_dyadic_near (ha : ∀ b, Continuous (α b)) (hb : ∀ y, Continuous (fun b => α b y))
    {U : Set B} (hu : U ∈ 𝓝 1)
    (hv : ∀ g : M.Loops x, ((fun b => matrixTrace (V.dyadicPi x) (α b (eta _ g))) '' U).Countable) :
    (traceOrbit α (matrixTrace (V.dyadicPi x))).Finite := by
  obtain ⟨S,hS,hg⟩ := M.finite_alphabet hs (M.point x)
  let P := Energy.tests S (2*r^2)
  letI : Finite P := (Energy.finite_tests hS _).to_subtype
  let χ := fun b => matrixTrace (V.dyadicPi x) ∘ α b
  let F := fun (v : M.LoopCompletion x → ℚ_[2]) (g : P) => v (eta _ g.val)
  have hi : InjOn F (χ '' U) := by
    rintro _ ⟨a,_,rfl⟩ _ ⟨b,_,rfl⟩ hab
    let ρ := fun b => (V.dyadicPi x).comp ((α b).toMonoidHom.comp (eta (M.Loops x)))
    have hc (b : B) := (V.continuous_matrixTrace x).comp (ha b)
    exact funext (completed_ext (hc a) (hc b) (Energy.trace_eq_of_short (ρ a) (ρ b) hg
      (fun w hw hl => congrFun hab ⟨_,w,hw,hl,rfl⟩)))
  have hc : (χ '' U).Countable := by
    refine MapsTo.countable_of_injOn ?_ hi (countable_univ_pi fun g : P => hv g.val)
    rintro _ ⟨b,hb,rfl⟩ g _
    exact ⟨b,hb,rfl⟩
  let W := fun a => {b : B | b*a⁻¹ ∈ U}
  have hW (a) : W a ∈ 𝓝 a := by
    have ht : Tendsto (fun b : B => b*a⁻¹) (𝓝 a) (𝓝 1) := by
      simpa using (show Continuous (fun b : B => b*a⁻¹) by fun_prop).tendsto a
    exact ht.eventually hu
  obtain ⟨L,_,hL⟩ := isCompact_univ.elim_nhds_subcover W fun a _ => hW a
  have he (a b) : χ (a*b) = χ a ∘ α b := by
    funext g
    simp only [χ,Function.comp_apply,map_mul,MulAut.mul_apply]
  have hr : (range χ).Countable := by
    refine (countable_iUnion fun a : (L : Set B) => hc.image (fun v => v ∘ α a.val)).mono ?_
    rintro _ ⟨b,rfl⟩
    obtain ⟨a,ha,ha'⟩ := mem_iUnion₂.mp (hL (mem_univ b))
    refine mem_iUnion.mpr ⟨⟨a,ha⟩,χ (b*a⁻¹),⟨_,ha',rfl⟩,?_⟩
    exact (he _ a).symm.trans (congrArg χ (inv_mul_cancel_right b a))
  have hχ : Continuous χ := continuous_pi fun g => (V.continuous_matrixTrace x).comp (hb g)
  exact GroupRigidity.finite_of_countable χ hχ hr (fun a b c h => by rw [he,he,h])

end
end ZilberPink.Fuchsian.MixedWords
