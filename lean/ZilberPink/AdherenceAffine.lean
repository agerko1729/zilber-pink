import ZilberPink.AdherenceChart

/-!
# Transporting the regular patch through an analytic change of coordinates
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

namespace AttachedChart
variable {d : ℕ} {x : Vec d} {S U : Set (Vec d)}

theorem of_interior (hs : S ∈ 𝓝 x) (hu : U ∈ 𝓝 x) : Nonempty (AttachedChart S x U) := by
  let g := fun y : Vec d => x+y
  have ha : AnalyticAt ℂ g 0 := analyticAt_const.add analyticAt_id
  have ht : Tendsto g (𝓝 0) (𝓝 x) := by simpa [g] using ha.continuousAt.tendsto
  refine ⟨d,g,fun y => y-x,ha,analyticAt_id.sub analyticAt_const,?_,?_,?_⟩
  · filter_upwards [ht.eventually (inter_mem hs hu)] with y hy
    exact ⟨hy,by simp [g]⟩
  · exact .of_forall (fun _ _ => by simp [g])
  intro T _ he
  simpa [g] using he.self_of_nhds

theorem push {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → Vec d} {q : Vec d → E} (hf : ∀ z, AnalyticAt ℂ f z) (hq : ∀ z, AnalyticAt ℂ q z)
    (hfq : ∀ y, f (q y) = y) (hqf : ∀ y, q (f y) = y)
    {w : E} (h₀ : f w = x) (L : AttachedChart (f ⁻¹' S) w (f ⁻¹' U)) :
    Nonempty (AttachedChart S x U) := by
  refine ⟨L.k,f ∘ L.g,L.q ∘ q,(hf _).comp L.analytic,
    L.inverse.comp_of_eq (hq _) (hqf _),?_,?_,?_⟩
  · filter_upwards [L.lands] with t ht
    exact ⟨ht.1,by simpa only [comp_apply,hqf] using ht.2⟩
  · have ht : Tendsto q (𝓝 (f (L.g 0))) (𝓝 (L.g 0)) := by
      simpa only [hqf] using (hq (f (L.g 0))).continuousAt.tendsto
    filter_upwards [ht.eventually L.covers] with y hy hy'
    have hy'' : q y ∈ f ⁻¹' S := by simpa only [mem_preimage,hfq] using hy'
    simp only [comp_apply,hy hy'',hfq]
  intro T hT he
  rw [← h₀]
  exact L.attached (f ⁻¹' T) (fun z hz => (hT _ hz).preimage (hf z) rfl) he

end AttachedChart
end
end ZilberPink.ComplexGerms
