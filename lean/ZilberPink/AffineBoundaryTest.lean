import ZilberPink.AffineTarget
import ZilberPink.SpreadOpen

/-!
# The boundary of a graph projects into a hypersurface

If the target has at least the dimension of the source,
every component of the projective graph boundary has
nondense image. Equivariance makes a single arithmetic
test on the standard affine chart sufficient.
-/

namespace ZilberPink.Coordinates

open Set ProjectiveModel

theorem ProjectiveModel.RegularInCharts.closure_ne_univ {X T : Type}
    [TopologicalSpace X] [TopologicalSpace T] [IrreducibleSpace X] [IrreducibleSpace T]
    {n m : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    {f : X → T} (hf : M.RegularInCharts N f) {Y : Subvariety X} {E : Set X}
    (hc : IsClosed E) (hE : E ⊂ (Y : Set X)) (hd : sdim Y ≤ sdim (whole T)) :
    closure (f '' E) ≠ univ := by
  classical
  haveI := M.noetherian
  obtain ⟨C,hC,hcl,hir,he⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  let F := fun D : Set X => closure (f '' D)
  have hF : IsClosed (⋃₀ (F '' C)) := by
    rw [sUnion_image]
    exact hC.isClosed_biUnion fun _ _ => isClosed_closure
  have hm : f '' E ⊆ ⋃₀ (F '' C) := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨D,hD,hx⟩ := he.subset hx
    exact ⟨F D,mem_image_of_mem _ hD,subset_closure (mem_image_of_mem _ hx)⟩
  intro hh
  have ht : (whole T : Set T) ⊆ ⋃₀ ((hC.image F).toFinset : Set (Set T)) := by
    rw [Set.Finite.coe_toFinset]
    change univ ⊆ _
    rw [← hh]
    exact closure_minimal hm hF
  have hu : ∀ A ∈ (hC.image F).toFinset, IsClosed A := by
    rintro A hA
    obtain ⟨D,_,rfl⟩ := (hC.image F).mem_toFinset.mp hA
    exact isClosed_closure
  obtain ⟨A,hA,hle⟩ := isIrreducible_iff_sUnion_isClosed.mp (whole T).isIrreducible _ hu ht
  obtain ⟨D,hD,rfl⟩ := (hC.image F).mem_toFinset.mp hA
  let Z : Subvariety X := ⟨D,hir _ hD,hcl _ hD⟩
  have hZ : Z < Y := (show D ⊆ E from he.symm ▸ subset_sUnion_of_mem hD).trans_lt hE
  have hi : hf.imageClosure Z = whole T := le_antisymm (subset_univ _) hle
  have hr := hf.sdim_imageClosure_le Z
  rw [hi] at hr
  exact (sdim_strictMono (M.height_lt_top _) hZ).not_ge (hd.trans hr)

namespace ModelObj

variable (A : ModelObj) {d : ℕ} (hs : A.M.StableOverAlgebraics)
    {f : A.X → (Ambient.target d).X} (hf : A.M.RegularInCharts (Ambient.target d).M f)
    (he : ∀ σ x, f (hs.act σ x) = (Ambient.stable (d+1)).act σ (f x))

include hf he in
theorem affine_boundary_test (hd : sdim (whole A.X) ≤ d) :
    ∃ p : PrimeChart.Pol d, p ≠ 0 ∧ PrimeChart.ArithmeticProjection.Algebraic p ∧
      ∀ u ∈ closure (range (A.ambientGraph (Ambient.target d) f)), ∀ v : Vec d,
        Ambient.embed v = u.snd → MvPolynomial.eval v p ≠ 0 → u ∈ range (A.ambientGraph (Ambient.target d) f) := by
  let B := Ambient.target d
  let K := A.ambient.product B
  let g := A.ambientGraph B f
  let E := closure (range g) \ range g
  let Y := (A.regular_ambientGraph B hf).imageClosure (whole A.X)
  let hB : B.M.StableOverAlgebraics := Ambient.stable (d+1)
  let hK := A.ambientGraph_stable B hB
  have hc : IsClosed E := isOpen_compl_iff.mp (A.isLocallyClosed_range_ambientGraph B hf).isOpen_coborder
  have hY : (Y : Set K.X) = closure (range g) := by
    change closure (g '' univ) = _
    rw [image_univ]
  have hle : E ⊂ (Y : Set K.X) := by
    rw [hY]
    let x := Classical.arbitrary A.X
    exact lt_of_le_of_ne diff_subset fun h => (h.ge (subset_closure (mem_range_self x))).2 (mem_range_self x)
  have hdim : sdim Y ≤ sdim (whole B.X) := by
    have h : B.M.SmoothOfDim d := Ambient.smoothOfDim d
    exact ((A.regular_ambientGraph B hf).sdim_imageClosure_le _).trans (hd.trans_eq (congrArg Int.ofNat h.eq_height))
  let π : K.X → B.X := Product.snd
  have hπ : K.M.RegularInCharts B.M π := A.ambient.M.regular_snd B.M
  let W := closure (π '' E)
  have hn : W ≠ univ := hπ.closure_ne_univ hc hle hdim
  have hact (σ : ArithmeticAut) (u : K.X) :
      hK.act σ u = ⟨A.ambient_stable.act σ u.fst,hB.act σ u.snd⟩ :=
    A.ambient.M.act_segre B.M A.ambient_stable hB σ u
  have hg (σ : ArithmeticAut) : MapsTo (hK.act σ) (range g) (range g) := by
    rintro _ ⟨x,rfl⟩
    refine ⟨hs.act σ x,?_⟩
    rw [hact]
    exact Product.ext (A.intoAmbient_coordinates.act_eq hs A.ambient_stable σ x) (he σ x)
  have hi (σ : ArithmeticAut) : MapsTo (hB.act σ) W W := by
    apply MapsTo.closure _ (hB.act σ).continuous
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨hK.act σ x,⟨(hg σ).closure (hK.act σ).continuous hx.1,hK.mapsTo_compl hg σ hx.2⟩,
      congrArg π (hact σ x)⟩
  obtain ⟨p,hp,ha,hz⟩ := Ambient.exists_affine_test (A := W) isClosed_closure hn hi
  refine ⟨p,hp,ha,fun u hu v hv ht => by_contra fun hh => ht (hz v ?_)⟩
  exact subset_closure ⟨u,⟨hu,hh⟩,hv.symm⟩

end ModelObj
end ZilberPink.Coordinates
