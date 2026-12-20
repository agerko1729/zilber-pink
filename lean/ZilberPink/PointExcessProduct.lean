import ZilberPink.PointExcessSets

/-!
# Excess adds on products of relative inputs
-/

namespace ZilberPink.Coordinates.PointExcess

open Set
noncomputable section
variable {A B : ModelObj} {r s t : ℕ} {Y : Subvariety A.X} {Z : Subvariety B.X}
    {U : Variation A.M r} {V : Variation B.M s} {W : Variation (A.M.segre B.M) t}
    {x : A.X} {y : B.X}

theorem excess_product (hx : x ∈ (Y : Set A.X)) (hy : y ∈ (Z : Set B.X))
    (hU : W.LocalHodgeRepresentation (U.pullback (A.M.regular_fst B.M)))
    (hV : W.LocalHodgeRepresentation (V.pullback (A.M.regular_snd B.M))) :
    U.data.e Y - U.pointOrbitRank x + (V.data.e Z - V.pointOrbitRank y) ≤
      W.data.e (A.M.productVariety B.M Y Z) - W.pointOrbitRank ⟨x,y⟩ := by
  letI := (A.M.segre B.M).t1
  let P := A.M.productVariety B.M
  have h₁ := hU.increment (A.product B).smooth (show P (point x) Z ≤ P Y Z from
    fun _ hu => ⟨(singleton_subset_iff.mpr hx) hu.1,hu.2⟩)
  have h₂ := hV.increment (A.product B).smooth (show P (point x) (point y) ≤ P (point x) Z from
    fun _ hu => ⟨hu.1,(singleton_subset_iff.mpr hy) hu.2⟩)
  simp only [P,(U.pullback_ranks _ A.smooth _).2,product_image_fst,U.domain_point] at h₁
  simp only [P,(V.pullback_ranks _ B.smooth _).2,product_image_snd,V.domain_point] at h₂
  have he : A.M.productVariety B.M (point x) (point y) = point (⟨x,y⟩ : (A.product B).X) :=
    le_antisymm (fun _ h => ProjectiveModel.Product.ext h.1 h.2) (singleton_subset_iff.mpr ⟨rfl,rfl⟩)
  rw [he,W.domain_point] at h₂
  simp only [Variation.source_defect_sdim,A.M.sdim_productVariety]
  omega

variable (hA : A.M.StableOverAlgebraics) (hB : B.M.StableOverAlgebraics)

include hA hB in
theorem arithmetic_product (hx : Chow.DefinedOverAlgebraics A.M.chow {x}) (hy : Chow.DefinedOverAlgebraics B.M.chow {y}) :
    Chow.DefinedOverAlgebraics (A.product B).M.chow {⟨x,y⟩} := by
  letI := (A.M.segre B.M).t1
  let h := A.M.stableOverAlgebraics_segre B.M hA hB
  apply h.defined_of_mapsTo isClosed_singleton
  rintro σ _ rfl
  have h₁ : hA.act σ x = x := (hA.image_eq_of_definedOverAlgebraics hx σ).subset ⟨x,rfl,rfl⟩
  have h₂ : hB.act σ y = y := (hB.image_eq_of_definedOverAlgebraics hy σ).subset ⟨y,rfl,rfl⟩
  exact (A.M.act_segre B.M hA hB σ ⟨x,y⟩).trans (congrArg₂ ProjectiveModel.Product.mk h₁ h₂)

variable {arith : Prop} {i j : ℤ}

theorem Dense.product (pa : arith → A.M.StableOverAlgebraics) (pb : arith → B.M.StableOverAlgebraics)
    (h : Dense arith U Y i) (g : Dense arith V Z j)
    (hU : W.LocalHodgeRepresentation (U.pullback (A.M.regular_fst B.M)))
    (hV : W.LocalHodgeRepresentation (V.pullback (A.M.regular_snd B.M))) :
    Dense (A := A.product B) arith W (A.M.productVariety B.M Y Z) (i+j) := by
  intro w hw
  refine mem_closure_iff.mpr fun O ho hw' => ?_
  obtain ⟨x,hx,hY,ha,hi⟩ := mem_closure_iff.mp (h hw.1) _ (ho.preimage (A.M.regular_mk_right B.M w.snd).continuous) hw'
  obtain ⟨y,hy,hZ,hb,hj⟩ := mem_closure_iff.mp (g hw.2) _ (ho.preimage (A.M.regular_mk_left B.M x).continuous) hx
  exact ⟨⟨x,y⟩,hy,⟨hY,hZ⟩,fun hr => arithmetic_product (pa hr) (pb hr) (ha hr) (hb hr),
    (add_le_add hi hj).trans (excess_product hY hZ hU hV)⟩

end
end ZilberPink.Coordinates.PointExcess
