import ZilberPink.SpinDimensionLocal
import ZilberPink.SpinDimensionFlat
import ZilberPink.SpinDimensionVisible
import ZilberPink.SpinDimensionModel

/-! Local ternary presentations of the moving adjoint, with fixed rational quotient matrices. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Matrix Module Coordinates Set Filter
open scoped Topology
noncomputable section

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}
  (D : V.MonodromySplit A.smooth z) (J : LieIdeal ℂ (D.movingLie ℂ))
open Permuted (Block)
variable {L : Block D.s} {a : Fin 3 → ℤ} {H : A.X → Mat 3} {i : A.X}

theorem shape_of_frame (h : TernaryIdeals D) (hf : A.M.Near i (AtFrame D L i a H)) : Shape a := by
  have hB := hf.self.2.1
  apply shape_of_adjacent hB
  by_contra! hn
  have hc := HorizontalExtension.near_step_eq_of_no_adjacent A.smooth (plotHodgeAt D L i hf) hn
  obtain ⟨j,hj⟩ : ∃ j, 0 ≤ a j := by
    obtain ⟨k,hk⟩ := hB.exists_complement 0
    rcases le_total 0 (a 0) with h'|h'
    · exact ⟨0,h'⟩
    exact ⟨k,by omega⟩
  let v := (H i).col j
  have hv : v ∈ step a (H i) 0 := piece_le_step hj (column_in_piece a (H i) j)
  have hz : L.proj.sectionMap.mulVec v = 0 := by
    apply eq_zero_of_fixed_step D h (i:=i)
    exact (hf.and hc).mono fun y ⟨hy,he⟩ =>
      hy.2.2.2.maps_step hy.2.1.basis (D.moving.basis i y hy.1) 0 ((he 0).symm ▸ hv)
  have hv' : (H i).col j = 0 := L.section_injective (hz.trans (mulVec_zero _).symm)
  have he := congrArg (H i)⁻¹.mulVec hv'
  rw [←mulVec_single_one,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hB.basis),
    one_mulVec,mulVec_zero] at he
  simpa using congrFun he j

theorem local_factor (h : TernaryIdeals D) (hJ : IsAtom J) (hL : Supported D J L) (x : A.X) :
    ∃ F : A.X → Frame, A.M.Near x (fun y => (F y).Q = L.Q ∧
      WeightZeroMap L.proj.q D.moving.variation.label (D.moving.variation.H x y) (F y).label (F y).H ∧
      WeightZeroMap L.proj.sectionMap (F y).label (F y).H D.moving.variation.label (D.moving.variation.H x y)) := by
  classical
  obtain ⟨a,H,hH⟩ := exists_frame D J L x hJ hL
  have hs := shape_of_frame D h hH
  let F : A.X → Frame := fun y => if hy : AtFrame D L x a H y then ⟨a,L.Q,H y,hy.2.1,hs⟩
    else ⟨a,L.Q,H x,hH.self.2.1,hs⟩
  refine ⟨F,hH.mono fun y hy => ?_⟩
  simp only [F,dif_pos hy]
  exact ⟨True.intro,hy.2.2⟩

theorem TernaryIdeals.local_splittings {D : V.MonodromySplit A.smooth z} (h : TernaryIdeals D) :
    ∃ (n : ℕ) (P : Fin n → MTQuotient D.s 3), ∀ x, ∃ F : A.X → Fin n → Frame,
      A.M.Near x (fun y => Splits (F y) P D.moving.variation.label (D.moving.variation.H x y) ∧
        ∀ j, (F y j).Q = (F x j).Q) := by
  obtain ⟨n,L,hL,he⟩ := h.projections
  choose J hJ hK using hL
  refine ⟨n,fun j => (L j).proj,fun x => ?_⟩
  choose G hG using fun j => local_factor D (J j) h (hJ j) (hK j) x
  refine ⟨fun y j => G j y,?_⟩
  let T (y : A.X) (j : Fin n) := (G j y).Q = (L j).Q ∧
    WeightZeroMap (L j).proj.q D.moving.variation.label (D.moving.variation.H x y) (G j y).label (G j y).H ∧
    WeightZeroMap (L j).proj.sectionMap (G j y).label (G j y).H D.moving.variation.label (D.moving.variation.H x y)
  have ht : A.M.Near x (fun y => ∀ j, T y j) := by
    apply (A.M.eventually_point_iff x (fun u => ∀ j, T (A.M.value u) j)).mp
    exact eventually_all.mpr fun j => (A.M.eventually_point_iff x (fun u => T (A.M.value u) j)).mpr (hG j)
  exact ht.mono fun y hy => ⟨⟨fun j => (hy j).2.1,fun j => (hy j).2.2,he⟩,
    fun j => (hy j).1.trans (ht.self j).1.symm⟩

theorem TernaryIdeals.domain_eq {D : V.MonodromySplit A.smooth z} (h : TernaryIdeals D) :
    D.moving.variation.data.a (whole A.X) * 3 = D.s := by
  obtain ⟨n,P,hP⟩ := h.local_splittings
  have hd := moving_domain_eq (ι:=Fin n) D (fun x => by
    obtain ⟨F,hF⟩ := hP x
    exact ⟨F x,P,hF.self.1⟩)
  obtain ⟨F,hF⟩ := hP z
  have hh := hF.self.1.dimension_eq
  omega

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
