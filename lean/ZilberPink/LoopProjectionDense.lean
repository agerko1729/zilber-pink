import ZilberPink.LoopProjectionCover
import ZilberPink.ZariskiDensity

/-!
# A nonmeagre projection with all its sheets cannot be confined to a proper subvariety
-/

namespace ZilberPink.Coordinates.LoopProjection

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel MvPolynomial
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n d k : ℕ} {M : ProjectiveModel X n} (G : M.CoverProjection d)

variable {A : Set (Vec d)} {Y : Set X}

theorem dense_of_all_sheets (hA : A ⊆ base G) (ha : ¬ IsMeagre A) (hY : IsClosed Y)
    (he : ∀ t : source G, (G.proj t).val ∈ A → M.value t.val ∈ Y) : Y = univ := by
  by_contra hY'
  have hy : ¬ (whole X : Set X) ⊆ Y := fun h => hY' (eq_univ_of_forall fun x => h (mem_univ x))
  have hm : Dense (M.value ⁻¹' Yᶜ) := by
    have h := M.closure_diff hY hy
    change closure (M.value ⁻¹' (univ \ Y)) = M.value ⁻¹' univ at h
    rw [show univ \ Y = Yᶜ by ext; simp,preimage_univ] at h
    exact dense_iff_closure_eq.mpr h
  have hd : Dense ((M.value ∘ (Subtype.val : source G → M.Points)) ⁻¹' Yᶜ) :=
    hm.preimage (G.openU.preimage M.continuous_value).isOpenMap_subtype_val
  let p := (fun t : source G => (G.proj t).val)
  have ho : IsOpenMap p := (open_base G).isOpenMap_subtype_val.comp G.cover.isOpenMap
  have hc : Continuous p := continuous_subtype_val.comp G.cover.continuous
  let K := (M.value ∘ (Subtype.val : source G → M.Points)) ⁻¹' Y
  have hk : IsClosed K := hY.preimage (M.continuous_value.comp continuous_subtype_val)
  have hh : p ⁻¹' closure A ⊆ K :=
    ho.preimage_closure_subset_closure_preimage.trans (closure_minimal he hk)
  apply ha
  apply IsNowhereDense.isMeagre
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff_nhds.mp (interior_subset hx) _ (isOpen_interior.mem_nhds hx)
  obtain ⟨z,hz⟩ := G.onto ⟨y,hA hy'⟩
  have hz' : p z ∈ interior (closure A) := by rw [show p z = y from congrArg Subtype.val hz];exact hy
  obtain ⟨b,hb,hb'⟩ := mem_closure_iff_nhds.mp (hd z) _ ((isOpen_interior.preimage hc).mem_nhds hz')
  exact hb' (hh (show p b ∈ closure A from interior_subset hb))

end
end ZilberPink.Coordinates.LoopProjection
