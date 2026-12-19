import ZilberPink.DyadicLieClosure
import ZilberPink.DyadicLieTangent
import ZilberPink.ARRegularHom

/-!
# Density of local integral points

For a rational matrix group with connected complex points, every
finite-index subgroup of its integral points at any prime has the
whole group as its complex Zariski closure in GL. The statement
holds for every field embedding, without topological compatibility.
In particular the invariant subspaces agree under regular actions.
-/

namespace ZilberPink.Coordinates.PadicLie

open Set MatrixWords
noncomputable section

variable {r p : ℕ} [Fact p.Prime] {G : Set (Mat r)} {H : Subgroup (IntegralUnit r p)}

def embedded (H : Subgroup (IntegralUnit r p)) (f : ℚ_[p] →+* ℂ) : H →* Mat r :=
  f.mapMatrix.toMonoidHom.comp (inField.comp H.subtype)

theorem range_embedded (f : ℚ_[p] →+* ℂ) :
    range (embedded H f) = f.mapMatrix '' (inField '' (H : Set (IntegralUnit r p))) := by
  ext B
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨_,⟨g.val,g.property,rfl⟩,rfl⟩
  rintro ⟨_,⟨g,hg,rfl⟩,rfl⟩
  exact ⟨⟨g,hg⟩,rfl⟩

theorem range_subset (hG : RationalGroup G) (hH : H ≤ group hG p) (f : ℚ_[p] →+* ℂ) :
    range (embedded H f) ⊆ G := by
  rintro _ ⟨g,rfl⟩
  exact (points_iff hG f _).mp (hH g.property)

theorem lie_le_tangent (hG : RationalGroup G) (hi : H.relIndex (group hG p) ≠ 0) (f : ℚ_[p] →+* ℂ) :
    lieSpace hG ≤ Arithmetic.matrixTangent (range (embedded H f)) := by
  rw [range_embedded]
  obtain ⟨n,b,_,hb,he⟩ := hG.integral_lie_basis
  rw [← hb,Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  choose A ha using he i
  let X : Square r ℤ := A
  have hX : X.map (Int.castRingHom ℂ) = b i := Matrix.ext ha
  have hm : X.map (Int.castRingHom ℂ) ∈ lieSpace hG := by
    rw [hX,← hb]
    exact Submodule.subset_span (mem_range_self i)
  have ht : Arithmetic.Tangent ℚ_[p] (inField '' (H : Set (IntegralUnit r p)))
      (X.map (Int.castRingHom ℚ_[p])) := integral_tangent hG hi hm
  have hf : f.mapMatrix (X.map (Int.castRingHom ℚ_[p])) = b i := by
    rw [← hX]
    ext j k
    exact map_intCast f _
  rw [← hf]
  exact ht.of_embedding f

theorem dense (hG : RationalGroup G) (hc : IsPreconnected G)
    (hi : H.relIndex (group hG p) ≠ 0) (f : ℚ_[p] →+* ℂ) :
    G ⊆ frameClosure (range (embedded H f)) := by
  refine hG.subset_frameClosure_of_tangent hc ⟨1,map_one _⟩ ?_ (lie_le_tangent hG hi f)
  rintro _ ⟨g,rfl⟩ _ ⟨h,rfl⟩
  exact ⟨g*h,map_mul _ _ _⟩

theorem frameClosure_eq (hG : RationalGroup G) (hc : IsPreconnected G)
    (hH : H ≤ group hG p) (hi : H.relIndex (group hG p) ≠ 0) (f : ℚ_[p] →+* ℂ) :
    frameClosure (range (embedded H f)) = G :=
  Subset.antisymm (fun _ h => hG.mem_of_affine (affine_mono (range_subset hG hH f) h.2) h.1)
    (dense hG hc hi f)

theorem invariant_iff (hG : RationalGroup G) (hc : IsPreconnected G)
    (hH : H ≤ group hG p) (hi : H.relIndex (group hG p) ≠ 0) (f : ℚ_[p] →+* ℂ)
    {s : ℕ} {F : Mat r → Mat s} (hr : ∀ i j, FrameRegular (fun A => F A i j))
    (U : Submodule ℂ (Vec s)) :
    (∀ g : H, MapsTo (F (embedded H f g)).mulVec U U) ↔ ∀ T ∈ G, MapsTo (F T).mulVec U U := by
  have he := range_subset hG hH f
  refine ⟨fun h T hT => ?_, fun h g => h _ (he (mem_range_self g))⟩
  apply mapsTo_of_mem_affine (S := F '' range (embedded H f))
  · rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    exact h g
  intro q hq
  exact (FrameRegular.eval_polynomial (fun ij : Fin s × Fin s => hr ij.1 ij.2) q).zero_of_mem_closure
    (fun _ hx => hG.det_ne (he hx)) (fun _ hx => hq _ (mem_image_of_mem _ hx)) (dense hG hc hi f hT)

end
end ZilberPink.Coordinates.PadicLie
