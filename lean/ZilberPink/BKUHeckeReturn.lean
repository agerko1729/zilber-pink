import ZilberPink.BKUHeckeClosed
import ZilberPink.BKUHeckeComponent
import ZilberPink.BKUReturnMatch

/-!
# A rational return on an arithmetic curve has an algebraic center
-/

namespace ZilberPink.Coordinates.ReturnLocus

open Function Set Filter
open scoped Topology
noncomputable section

open HodgeSum MatrixWords
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (x : B.X) (e : RationalChange r)

/-- One component through the center projects densely to both curves. Its
finite intersection with the diagonal is defined over the algebraic numbers. -/
theorem algebraic_of_return (hb : B.M.StableOverAlgebraics) (hd : sdim (whole B.X) = 1)
    (ha : V.data.a (whole B.X) = 1) (he : e.l ∈ V.genericGroup x)
    (hfix : ∀ p, step V.label (e.l * V.H x x) p = step V.label (V.H x x) p)
    (hm : ¬ B.M.Near x (fun y => ∀ p, step V.label (e.l * V.H x y) p = step V.label (V.H x y) p)) :
    B.M.AlgebraicPoint x := by
  let C := B.product B
  let z : C.X := ⟨x,x⟩
  let P := fun u : C.X => u.fst ≠ u.snd ∧ u.fst ≠ x ∧ u.snd ≠ x
  obtain ⟨S,hS,hr,ht⟩ := closed_matches V x e hfix hm
  have hf := V.frequently_matching_of_return B.smooth ha x e he hfix hm
  have hh : ∃ᶠ t in 𝓝 (C.M.point z), C.M.value t ∈ S ∧ P (C.M.value t) := by
    refine (hf.and_eventually ((C.M.eventually_point_iff z
      (fun t => Match V x e (C.M.value t) → C.M.value t ∈ S)).mpr ht)).mono ?_
    rintro t ⟨⟨hn,hl,hu,_,_,ha'⟩,hg⟩
    exact ⟨hg ha',hn,hl,hu⟩
  obtain ⟨Y,hY,hz,u,hu,hn,hl,hv⟩ := component_through C hS hh
  have h₁ := dominant_on_curve hd.le (B.M.regular_fst B.M) hz hu hl
  have h₂ := dominant_on_curve hd.le (B.M.regular_snd B.M) hz hu hv
  have h₃ := hr Y hY
  have hp : sdim (whole (B.product B).X) = 2 := by
    change sdim (whole (B.M.Product B.M)) = 2
    rw [← B.M.productVariety_whole B.M, B.M.sdim_productVariety, hd]
    norm_num
  have hy : sdim Y < sdim (whole (B.product B).X) :=
    sdim_strictMono C.smooth.1 (lt_of_le_of_ne (le_whole Y) (fun h => h₃.ne (congrArg _ h)))
  have hy' : 1 ≤ sdim Y := (hd.symm.trans (congrArg sdim h₁.symm)).trans_le
    ((B.M.regular_fst B.M).sdim_imageClosure_le Y)
  have haY := V.product_divisor_defined V rfl (B.M.stableOverAlgebraics_segre B.M hb hb)
    h₁ h₂ h₃ (by omega)
  exact algebraic_diagonal_of_intersection hb (by omega) haY hz hu hn

end
end ZilberPink.Coordinates.ReturnLocus
