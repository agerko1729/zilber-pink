import ZilberPink.AAWFamily
import ZilberPink.ArithmeticGainDrops
import ZilberPink.ArithmeticSpreadDimension
import ZilberPink.ProductOrbitDrop
import ZilberPink.UFFiberDimension
import ZilberPink.ABZExceptional

/-!
# Optimality in a spread over the algebraic numbers

Assume that all special subvarieties of the ambient variation are
defined over the algebraic numbers. A finiteness test for source
optima that works on every input also works on their arithmetic
envelopes. The input may have transcendental coefficients.
-/

/-! ## Spreading every source optimum of a complex closed input -/

namespace ZilberPink.Coordinates.Variation

open Set ProjectiveModel
noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r}

/-- Put the input in a family defined over the algebraic numbers.
An optimum lifts to the envelope of its copy in the specified fiber.
All complex competitors in the total space are allowed. -/
theorem ArithmeticSpecials.exists_optimal_spread (h : V.ArithmeticSpecials (B := B))
    (hb : B.M.StableOverAlgebraics) {Y : Set B.X} (hc : IsClosed Y) :
    ∃ (A : ModelObj) (C : Set A.X) (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f),
      IsClosed C ∧ ∀ Z ∈ optima V.data.e (inside Y),
        ∃ T ∈ optima (V.pullback hf).data.e (inside C), hf.imageClosure T = hb.envelope Z := by
  obtain ⟨D,R,t,ht,hR,hd⟩ := B.exists_projective_coefficient_family hb hc
  let E := D.ambient
  let A := E.product B
  have he : E.M.StableOverAlgebraics := D.ambient_stable
  have ha : A.M.StableOverAlgebraics := E.M.stableOverAlgebraics_segre B.M he hb
  have π : A.M.RegularInCharts E.M Product.fst := E.M.regular_fst B.M
  have f : A.M.RegularInCharts B.M Product.snd := E.M.regular_snd B.M
  let P := he.envelope (point t)
  let C : Set A.X := {u | u.snd ∈ R u.fst} ∩ Product.fst ⁻¹' (P : Set E.X)
  refine ⟨A,C,_,f,hR.inter (P.isClosed.preimage π.continuous),fun Z hZ => ?_⟩
  let K : Subvariety A.X := E.M.productVariety B.M (point t) Z
  let T := ha.envelope K
  have hπ := fun σ u => congrArg Product.fst (E.M.act_segre B.M he hb σ u)
  have hp : π.imageClosure T = P :=
    (π.imageClosure_envelope ha he hπ K).trans (congrArg he.envelope (product_image_fst _ _))
  have hf : f.imageClosure T = hb.envelope Z :=
    (f.imageClosure_envelope ha hb (fun σ u => congrArg Product.snd (E.M.act_segre B.M he hb σ u)) K).trans
      (congrArg hb.envelope (product_image_snd _ _))
  have hk : (K : Set A.X) ⊆ {u | u.snd ∈ R u.fst} := by
    intro u hu
    change u.snd ∈ R u.fst
    rw [show u.fst = t from hu.1,ht]
    exact hZ.1 hu.2
  have hT : (T : Set A.X) ⊆ C := fun u hu =>
    ⟨A.M.arithmeticClosure_minimal hd hk hu, hp ▸ (show u.fst ∈ (π.imageClosure T : Set E.X) from
      subset_closure ⟨u,hu,rfl⟩)⟩
  have hr : (V.pullback f).data.a T = V.data.a Z := by
    rw [(V.pullback_ranks f B.smooth _).2,hf,h.domain_envelope hb]
  have hg : sdim P + sdim Z ≤ sdim T := by
    have hh := π.dimension_gain_envelope ha he hπ K
    rw [show π.imageClosure K = point t from product_image_fst _ _,
      show sdim K = sdim (point t) + sdim Z from E.M.sdim_productVariety B.M _ _,E.point_dim] at hh
    change sdim P - 0 ≤ sdim T - (0 + sdim Z) at hh
    omega
  refine ⟨T,⟨hT,fun W hW hl => ?_⟩,hf⟩
  -- The parameter projection cannot gain dimension. A strict
  -- enlargement therefore gives a strictly larger fiber component.
  have hWP : π.imageClosure W ≤ P :=
    closure_minimal (image_subset_iff.mpr (fun _ hu => (hW hu).2)) P.isClosed
  letI := A.M.noetherian
  obtain ⟨H,hH,hKH⟩ := exists_maximal_inside (π.closed_fiberIn W t)
    (show K ∈ inside (fiberIn Product.fst W t) from fun _ hu => ⟨hl.le (ha.le_envelope K hu),hu.1⟩)
  have hHW : H ≤ W := fun _ hu => (hH.1 hu).1
  have hd' : sdim (f.imageClosure H) = sdim H := f.sdim_imageClosure_eq_of_injOn H
    (fun _ hu _ hv e => Product.ext ((hH.1 hu).2.trans (hH.1 hv).2.symm) e)
  have hY : f.imageClosure H ∈ inside Y := by
    apply closure_minimal _ hc
    rintro _ ⟨u,hu,rfl⟩
    have hy : u.snd ∈ R u.fst := (hW (hHW hu)).1
    rwa [(hH.1 hu).2,ht] at hy
  have hdim := π.fiber_dim hH
  have hbase := (sdim_strictMono E.smooth.1).monotone hWP
  have hlt := sdim_strictMono A.smooth.1 hl
  have hle : Z ≤ f.imageClosure H := by
    rw [← show f.imageClosure K = Z from product_image_snd _ _]
    exact closure_mono (image_mono hKH)
  have hstrict : Z < f.imageClosure H := lt_of_le_of_ne hle (fun e => by rw [← e] at hd'; omega)
  have hi := hZ.2 _ hY hstrict
  have hm := (V.pullback f).domain_mono hHW
  rw [(V.pullback_ranks f B.smooth H).2] at hm
  simp only [source_defect_sdim, hr] at hi ⊢
  omega

end
end ZilberPink.Coordinates.Variation

/-!
## Transporting restricted finiteness through a regular map

The image condition may depend on the ambient irreducible input. It
must persist when that input is shrunk. Off a smaller closed set a
member can be enlarged to realize exactly any larger image and at
least the same relative dimension.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.RegularInCharts
open Set TopologicalSpace
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m} {f : X → T}
  (hf : M.RegularInCharts N f)

/-- Allow different source and target defects. The strict growth
test is needed only for enlargements preserving or increasing
the dimension difference between a member and its image. -/
theorem finite_restricted_pullback [IrreducibleSpace X] [IrreducibleSpace T]
    {e : Subvariety X → ℤ} {d : Subvariety T → ℤ} {Q : Subvariety T → Subvariety T → Prop}
    (hg : ∀ {Z W}, Z < W → sdim Z - sdim (hf.imageClosure Z) ≤ sdim W - sdim (hf.imageClosure W) →
      e Z < e W → d (hf.imageClosure Z) < d (hf.imageClosure W))
    (hm : ∀ {U Y W}, U ≤ Y → Q Y W → Q U W)
    (ht : ∀ Y : Subvariety T, {W ∈ optima d (inside (Y : Set T)) | Q Y W}.Finite) (Y : Subvariety X) :
    {W ∈ optima e (inside (Y : Set X)) | Q (hf.imageClosure Y) (hf.imageClosure W)}.Finite := by
  letI := M.noetherian
  letI : WellFoundedLT (Subvariety X) :=
    StrictMono.wellFoundedLT (f := fun Z : Subvariety X => (⟨Z,Z.isClosed⟩ : Closeds X))
      (fun _ _ hlt => hlt)
  have hdim := sdim_strictMono (N.height_lt_top (whole T))
  have hi : Monotone hf.imageClosure := fun _ _ h => closure_mono (image_mono h)
  let S := fun Y : Subvariety X =>
    {W ∈ optima e (inside (Y : Set X)) | Q (hf.imageClosure Y) (hf.imageClosure W)}
  change (S Y).Finite
  induction Y using (wellFounded_lt (α := Subvariety X)).induction with
  | h Y ih =>
    obtain ⟨E,hE,hEY,hL⟩ := hf.exists_large_inverse_image Y
    obtain ⟨F,hF,hFY,hR⟩ := hf.generic_relative_dim Y
    let D := (Y : Set X) ∩ (E ∪ F)
    have hD : IsClosed D := Y.isClosed.inter (hE.union hF)
    have hd : D ⊂ (Y : Set X) := by
      obtain ⟨x,hx,h₁,h₂⟩ := Y.isIrreducible.2 Eᶜ Fᶜ hE.isOpen_compl hF.isOpen_compl
        (not_subset.mp hEY.not_ge) (not_subset.mp hFY)
      exact lt_of_le_of_ne inter_subset_left fun h => (h.ge hx).2.elim h₁ h₂
    have hbad := (finite_maximalMembers_inside hD).biUnion (fun U hu =>
      ih U (show (U : Set X) ⊂ Y from hu.1.trans_lt hd))
    let R := fun U : Subvariety T => maximalMembers (inside ((Y : Set X) ∩ f ⁻¹' (U : Set T)))
    have hgood := (ht (hf.imageClosure Y)).biUnion (show ∀ U ∈ _, (R U).Finite from
      fun U _ => finite_maximalMembers_inside (Y.isClosed.inter (U.isClosed.preimage hf.continuous)))
    apply (hbad.union hgood).subset
    rintro Z ⟨hz,hq⟩
    by_cases h : (Z : Set X) ⊆ D
    · obtain ⟨U,hu,hle⟩ := exists_maximal_inside hD h
      have hUY : U ≤ Y := (show (U : Set X) ⊆ D from hu.1).trans hd.le
      exact .inl (mem_iUnion₂.mpr ⟨U,hu,optimal_restrict hz hle hUY,hm (hi hUY) hq⟩)
    have hZE : ¬ (Z : Set X) ⊆ E := fun he => h (subset_inter hz.1 (he.trans subset_union_left))
    have hZF : ¬ (Z : Set X) ⊆ F := fun he => h (subset_inter hz.1 (he.trans subset_union_right))
    have ho : hf.imageClosure Z ∈ optima d (inside (hf.imageClosure Y : Set T)) := by
      refine ⟨hi hz.1,fun C hc hlt => ?_⟩
      obtain ⟨W,hw,hy,hle,hl⟩ := hL Z C hz.1 hZE hlt.le hc
      have hW := hR W hy (fun h => hZF (Subset.trans hw h))
      have hZ := hR Z hz.1 hZF
      have heq : hf.imageClosure W = C := hle.eq_or_lt.resolve_right (fun h => by
        have := hdim h
        omega)
      have hw' : Z < W := lt_of_le_of_ne hw (fun h => hlt.ne ((congrArg hf.imageClosure h).trans heq))
      rw [← heq]
      exact hg hw' (by rw [heq]; omega) (hz.2 W hy hw')
    have hc : Z ∈ R (hf.imageClosure Z) := by
      refine ⟨fun x hx => ⟨hz.1 hx,subset_closure ⟨x,hx,rfl⟩⟩,fun W hw hl => ?_⟩
      have heq : hf.imageClosure W = hf.imageClosure Z := le_antisymm
        (closure_minimal (image_subset_iff.mpr (hw.trans inter_subset_right)) (hf.imageClosure Z).isClosed)
        (hi hl.le)
      have hs := sdim_strictMono (M.height_lt_top (whole X)) hl
      have hb := hg hl (by rw [heq]; omega) (hz.2 W (hw.trans inter_subset_left) hl)
      rw [heq] at hb
      exact hb.false
    exact .inr (mem_iUnion₂.mpr ⟨hf.imageClosure Z,⟨ho,hq⟩,hc⟩)

end
end ZilberPink.Coordinates.ProjectiveModel.RegularInCharts

namespace ZilberPink.Coordinates
open Set
noncomputable section

variable {B C : ModelObj} {r : ℕ} {f : B.X → C.X} (hf : B.M.RegularInCharts C.M f)

namespace ProjectiveModel.RegularInCharts

theorem finite_on_images {d : Subvariety B.X → ℤ} {e : Subvariety C.X → ℤ}
    {P : Subvariety C.X → Prop}
    (hP : ∀ Y : Subvariety C.X, {Z ∈ optima e (inside (Y : Set C.X)) | P Z}.Finite)
    (hg : ∀ {Z W}, Z < W → sdim Z - sdim (hf.imageClosure Z) ≤ sdim W - sdim (hf.imageClosure W) →
      d Z < d W → e (hf.imageClosure Z) < e (hf.imageClosure W))
    {D : Set B.X} (hD : IsClosed D) :
    {Z ∈ optima d (inside D) | P (hf.imageClosure Z)}.Finite := by
  letI := B.M.noetherian
  have ht (Y : Subvariety B.X) :
      {Z ∈ optima d (inside (Y : Set B.X)) | P (hf.imageClosure Z)}.Finite :=
    hf.finite_restricted_pullback (Q := fun _ => P) hg (fun _ h => h) hP Y
  apply ((finite_maximalMembers_inside hD).biUnion fun Y _ => ht Y).subset
  rintro Z ⟨hz,hi⟩
  obtain ⟨Y,hY,hzy⟩ := exists_maximal_inside hD hz.1
  exact mem_iUnion₂.mpr ⟨Y,hY,optimal_restrict hz hzy hY.1,hi⟩

end ProjectiveModel.RegularInCharts
namespace Variation

theorem finite_selected_pullback (V : Variation C.M r) (hf : B.M.RegularInCharts C.M f)
    (P : Subvariety C.X → Prop)
    (hP : ∀ Y : Subvariety C.X, {Z ∈ optima V.data.e (inside (Y : Set C.X)) | P Z}.Finite)
    {D : Set B.X} (hD : IsClosed D) :
    {Z ∈ optima (V.pullback hf).data.e (inside D) | P (hf.imageClosure Z)}.Finite := by
  refine hf.finite_on_images (B:=B) hP ?_ hD
  intro Z W _ hd ho
  simp only [source_defect_sdim] at ho ⊢
  rw [(V.pullback_ranks hf C.smooth Z).2,(V.pullback_ranks hf C.smooth W).2] at ho
  omega

variable {V : Variation B.M r} {Y : Set B.X} {W : Subvariety B.X}
namespace ArithmeticSpecials

variable (h : V.ArithmeticSpecials (B := B)) (hb : B.M.StableOverAlgebraics)
include h

theorem optimum_component_envelope (ho : W ∈ optima V.data.e (inside Y)) :
    W ∈ maximalMembers (inside (Y ∩ (hb.envelope W : Set B.X))) := by
  refine ⟨subset_inter ho.1 (hb.le_envelope W), fun Z hz hlt => ?_⟩
  have ha := V.domain_mono (show Z ≤ hb.envelope W from Subset.trans hz inter_subset_right)
  rw [h.domain_envelope hb] at ha
  have hd := sdim_strictMono B.smooth.1 hlt
  have he := ho.2 Z (Subset.trans hz inter_subset_left) hlt
  rw [source_defect_sdim, source_defect_sdim] at he
  omega

/-- A finiteness test valid for optima on every input can be applied
to the arithmetic envelope of each member. The envelope is tested
on a spread with a common parameter space for this input. -/
theorem finite_selected_envelopes (P : Subvariety B.X → Prop)
    (hP : ∀ Z : Subvariety B.X, {T ∈ optima V.data.e (inside (Z : Set B.X)) | P T}.Finite)
    (hc : IsClosed Y) :
    {W ∈ optima V.data.e (inside Y) | P (hb.envelope W)}.Finite := by
  obtain ⟨A,C,f,hf,hC,hT⟩ := h.exists_optimal_spread hb hc
  have ht := V.finite_selected_pullback (B:=A) hf P hP hC
  letI := B.M.noetherian
  refine ((ht.image hf.imageClosure).biUnion fun Z _ =>
    finite_maximalMembers_inside (hc.inter Z.isClosed)).subset ?_
  rintro W ⟨ho,hw⟩
  obtain ⟨T,hopt,he⟩ := hT W ho
  exact mem_iUnion₂.mpr ⟨hb.envelope W, ⟨T,⟨hopt,he.symm ▸ hw⟩,he⟩, h.optimum_component_envelope hb ho⟩

end ArithmeticSpecials
end Variation
end
end ZilberPink.Coordinates
