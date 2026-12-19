import ZilberPink.CFTransfer

/-!
# Transfer along a surjective regular map with finite fibers

No finite group action and no closedness of the map are required.
Image closures of source subvarieties preserve dimension.
-/

namespace ZilberPink.Coordinates

open Set TopologicalSpace

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : T → X}
    (hf : N.RegularInCharts M f)

namespace ProjectiveModel.RegularInCharts

theorem sdim_imageClosure_of_finite_fibers (h : ∀ x, (f ⁻¹' {x}).Finite) (Y : Subvariety T) :
    sdim (hf.imageClosure Y) = sdim Y := by
  letI := N.t1
  obtain ⟨y, hy⟩ := Y.isIrreducible.1
  let A := f ⁻¹' {f y}
  letI : Finite A := (h (f y)).to_subtype
  let Z : Subvariety T := ⟨{y}, isIrreducible_singleton, isClosed_singleton⟩
  have hZ : Z ∈ maximalMembers (inside (fiberIn f Y (f y))) := by
    refine ⟨singleton_subset_iff.mpr ⟨hy, rfl⟩, fun C hC hlt => ?_⟩
    obtain ⟨b, hb⟩ := Cover.one_member C.isIrreducible (fun x : A => {x.val})
      (fun _ => isClosed_singleton) (fun x hx => ⟨⟨x, (hC hx).2⟩, rfl⟩)
    have he : y = b.val := hb (hlt.le (show y ∈ (Z : Set T) from rfl))
    exact hlt.not_ge (fun _ hx => (show _ = b.val from hb hx).trans he.symm)
  have hm : IsMin Z := by
    intro C hC
    obtain ⟨t, ht⟩ := C.isIrreducible.nonempty
    exact singleton_subset_iff.mpr ((show t = y from hC ht) ▸ ht)
  have hd : sdim Z = 0 := by rw [sdim, Order.height_eq_zero.mpr hm]; rfl
  have hi := hf.fiber_dim hZ
  exact le_antisymm (hf.sdim_imageClosure_le Y) (by omega)

theorem surjective_imageClosure (ho : Function.Surjective f) : Function.Surjective hf.imageClosure := by
  letI := N.noetherian
  intro Y
  obtain ⟨S, hS, hcl, hir, he⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (Y.isClosed.preimage hf.continuous)
  letI : Finite S := hS.to_subtype
  let L : S → Subvariety T := fun U => ⟨U.val, hir _ U.property, hcl _ U.property⟩
  have hcov : ∀ x ∈ (Y : Set X), ∃ U, x ∈ (hf.imageClosure (L U) : Set X) := by
    intro x hx
    obtain ⟨t, rfl⟩ := ho x
    have ht : t ∈ f ⁻¹' (Y : Set X) := hx
    rw [he] at ht
    obtain ⟨U, hU, hu⟩ := ht
    exact ⟨⟨U, hU⟩, subset_closure ⟨t, hu, rfl⟩⟩
  obtain ⟨U, hU⟩ := Cover.one_member Y.isIrreducible _ (fun U => (hf.imageClosure (L U)).isClosed) hcov
  refine ⟨L U, le_antisymm (closure_minimal (image_subset_iff.mpr ?_) Y.isClosed) hU⟩
  rw [he]
  exact subset_sUnion_of_mem U.property

end ProjectiveModel.RegularInCharts

variable [IrreducibleSpace X] [IrreducibleSpace T] {r : ℕ} {V : Variation M r}

theorem Variation.FiniteOptima.of_finite_fibers (hs : M.Smooth) (ho : Function.Surjective f)
    (hd : ∀ x, (f ⁻¹' {x}).Finite) (h : (V.pullback hf).FiniteOptima) : V.FiniteOptima := by
  have hdim := hf.sdim_imageClosure_of_finite_fibers hd
  have hlt : StrictMono hf.imageClosure := by
    intro Z Y hz
    refine lt_of_le_of_ne (closure_mono (image_mono hz.le)) ?_
    intro he
    have hh := sdim_strictMono (N.height_lt_top (whole T)) hz
    rw [← hdim Z, ← hdim Y, he] at hh
    exact lt_irrefl _ hh
  have he : V.data.e ∘ hf.imageClosure = (V.pullback hf).data.e := by
    funext Z
    change V.data.a (hf.imageClosure Z) - sdim (hf.imageClosure Z) = (V.pullback hf).data.a Z - sdim Z
    rw [(V.pullback_ranks hf hs Z).2, hdim]
  intro A hA
  have hc : hf.imageClosure '' inside (f ⁻¹' A) = inside A := by
    ext Y
    constructor
    · rintro ⟨Z, hZ, rfl⟩
      exact closure_minimal (image_subset_iff.mpr hZ) hA
    · intro hY
      obtain ⟨Z, rfl⟩ := hf.surjective_imageClosure ho Y
      exact ⟨Z, fun t ht => hY (subset_closure ⟨t, ht, rfl⟩), rfl⟩
  have hh := optima_subset_image hf.imageClosure V.data.e hc (fun _ _ _ _ hi => hlt hi)
  rw [he] at hh
  exact ((h _ (hA.preimage hf.continuous)).image _).subset hh

end ZilberPink.Coordinates
