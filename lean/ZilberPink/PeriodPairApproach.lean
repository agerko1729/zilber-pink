import ZilberPink.ArcResolutionDone
import ZilberPink.LiftBranchGeneric

/-!
# A generic lift preserving the pattern of zero coordinates
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

variable {F : Ultrafilter (Vec n)}

theorem generic_coordinates (hf : (F : Filter _) ≤ 𝓝 x) :
    ∃ (d : ℕ) (a : Vec d → Vec n) (L : Ultrafilter (Vec d)),
      AnalyticAt ℂ a 0 ∧ a 0 = x ∧ (L : Filter _) ≤ generic (0 : Vec d) ∧ Filter.map a (L : Filter _) = F ∧
      ∀ᶠ t in 𝓝[torus d] 0, ∀ i, a t i = 0 ↔ {y | y i = 0} ∈ F := by
  classical
  let B := fun i : Fin n => {y : Vec n | y i = 0}
  let T := Finset.univ.image B
  obtain ⟨k,g,hg,h₀,hl,he⟩ := resolves.tests hf T (by
    intro t ht
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht
    exact ZerosAt.zero (analyticAt_pi_iff.mp analyticAt_id i))
  obtain ⟨G,hG,hm⟩ := Resolution.lift_ultra hl
  obtain ⟨l,a,L,_,ha,ha₀,ht,hh,he'⟩ := Resolution.exists_generic_lift hG
  refine ⟨l,g ∘ a,L,hg.comp_of_eq ha ha₀,by simp [ha₀,h₀],hh,?_,?_⟩
  · rw [← Filter.map_map,he',hm]
  exact (ht.eventually he).mono (fun t h i => h (B i) (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))

end ArcResolution
end
end ZilberPink.Coordinates
