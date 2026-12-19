import ZilberPink.MixedImagePatch
import ZilberPink.GenericPeriodRank

/-!
# Taking the attained generic rank on a connected source chart
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ImagePatch

theorem exists_generic_rank {d : ℕ} {U : Set (Vec d)} {f : Vec d → Vec n}
    (ho : IsOpen U) (hc : IsPreconnected U) (hn : U.Nonempty) (hf : AnalyticOnNhd ℂ f U) :
    ∃ k ≤ n, (∀ t ∈ U, finrank ℂ (fderiv ℂ f t).toLinearMap.range ≤ k) ∧
      ∀ t ∈ U, ∃ᶠ u in 𝓝 t, finrank ℂ (fderiv ℂ f u).toLinearMap.range = k := by
  let R := fun t => finrank ℂ (fderiv ℂ f t).toLinearMap.range
  have he (t) : R t ≤ n := by simpa [R] using (fderiv ℂ f t).toLinearMap.range.finrank_le
  have hb : BddAbove (R '' U) := ⟨n,by rintro _ ⟨t,_,rfl⟩; exact he t⟩
  obtain ⟨u,hu,heq⟩ := Nat.sSup_mem (hn.image R) hb
  have hm (t) (ht : t ∈ U) : R t ≤ R u := by rw [heq]; exact le_csSup hb ⟨t,ht,rfl⟩
  refine ⟨R u,he u,hm,fun t ht => ?_⟩
  have hd := (isOpen_dense_derivative_rank ho hc hf ⟨u,hu,le_refl (R u)⟩).2
  intro hw
  obtain ⟨v,hv,hv'⟩ := ((mem_closure_iff_frequently.mp (hd ⟨t,ht⟩)).and_eventually
    ((continuous_subtype_val.tendsto ⟨t,ht⟩).eventually hw)).exists
  exact hv' ((hm _ v.property).antisymm hv)

end ImagePatch
end
end ZilberPink.Coordinates
