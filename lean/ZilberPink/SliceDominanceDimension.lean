import ZilberPink.SliceDominancePair

/-!
# Both projections of a fiber product over an affine line

Each component dominates the right factor if the left function
is nonconstant, and conversely with the factors exchanged.
-/

namespace ZilberPink.Coordinates.SliceDominance

open ProjectiveModel Function Set
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    {f : X → AffineLine.Space ∅} {g : T → AffineLine.Space ∅}

variable [IrreducibleSpace X] [IrreducibleSpace T]
    {U : Type} [TopologicalSpace U] {l : ℕ} {P : ProjectiveModel U l}

private theorem projection_bound (hf : M.RegularInCharts (AffineLine.model ∅) f)
    {a : U → X} {b : U → T} (ha : P.RegularInCharts M a) (hb : P.RegularInCharts N b)
    (hi : ∀ u v, a u = a v → b u = b v → u = v)
    (Y : Subvariety X) (Z : Subvariety T) (hn : ¬ (f '' (Y : Set X)).Subsingleton)
    (W : Subvariety U) (hd : sdim Y + sdim Z - 1 ≤ sdim W)
    (hW : ∀ t ∈ (W : Set U), a t ∈ (Y : Set X) ∧ b t ∈ (Z : Set T) ∧ f (a t) = g (b t)) :
    hb.imageClosure W = Z ∧ sdim W = sdim Y + sdim Z - 1 := by
  letI := P.t1
  letI := P.noetherian
  obtain ⟨u,hu⟩ := W.isIrreducible.nonempty
  obtain ⟨V,hV,_⟩ := exists_maximal_inside (hb.closed_fiberIn W (b u))
    (Z := ZilberPink.point u) (singleton_subset_iff.mpr ⟨hu,rfl⟩)
  have ht := hb.fiber_dim hV
  have he : ∀ v ∈ (V : Set U), b v = b u := fun _ h => (hV.1 h).2
  have hj : InjOn a (V : Set U) := fun v hv w hw h => hi v w h ((he v hv).trans (he w hw).symm)
  have hs : (ha.imageClosure V : Set X) ⊆ fiberIn f Y (g (b u)) := by
    apply closure_minimal _ (hf.closed_fiberIn _ _)
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨h₁,_,h₂⟩ := hW v (hV.1 hv).1
    exact ⟨h₁,h₂.trans (congrArg g (he v hv))⟩
  have hv : ha.imageClosure V < Y := by
    apply lt_of_le_of_ne (hs.trans inter_subset_left)
    intro h
    rw [h] at hs
    apply hn
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact ((hs hx).2 : f x = _).trans ((hs hy).2 : f y = _).symm
  have hlt := sdim_strictMono (M.height_lt_top (whole X)) hv
  rw [ha.sdim_imageClosure_eq_of_injOn V hj] at hlt
  have hz : hb.imageClosure W ≤ Z := closure_minimal (image_subset_iff.mpr fun v hv => (hW v hv).2.1) Z.isClosed
  have hk : hb.imageClosure W = Z := by
    by_contra hh
    have h := sdim_strictMono (N.height_lt_top (whole T)) (lt_of_le_of_ne hz hh)
    omega
  exact ⟨hk,by rw [hk] at ht; omega⟩

variable (hf : M.RegularInCharts (AffineLine.model ∅) f) (hg : N.RegularInCharts (AffineLine.model ∅) g)
    (Y : Subvariety X) (Z : Subvariety T) {W : Subvariety (M.Product N)}
include hf hg

theorem dominates_right (hn : ¬ (f '' (Y : Set X)).Subsingleton)
    (hW : W ∈ maximalMembers (inside (pairs M N f g Y Z))) :
    (M.regular_snd N).imageClosure W = Z ∧ sdim W = sdim Y + sdim Z - 1 :=
  projection_bound (g := g) hf (M.regular_fst N) (M.regular_snd N) (fun _ _ => Product.ext)
    Y Z hn W (dimension hf hg Y Z hW) (fun _ h => hW.1 h)

theorem dominates_left (hn : ¬ (g '' (Z : Set T)).Subsingleton)
    (hW : W ∈ maximalMembers (inside (pairs M N f g Y Z))) :
    (M.regular_fst N).imageClosure W = Y ∧ sdim W = sdim Y + sdim Z - 1 := by
  rw [add_comm (sdim Y)]
  apply projection_bound (g := f) hg (M.regular_snd N) (M.regular_fst N) (fun _ _ h k => Product.ext k h)
    Z Y hn W (by rw [add_comm (sdim Z)]; exact dimension hf hg Y Z hW)
  intro t ht
  obtain ⟨ha,hb,he⟩ := hW.1 ht
  exact ⟨hb,ha,he.symm⟩

end
end ZilberPink.Coordinates.SliceDominance
