import ZilberPink.SpreadOpen
import ZilberPink.RationalSweepPiece

/-!
# Smooth arithmetic charts carrying translated coordinates

For any prescribed finite length the coordinates and all their
chosen integer translates avoid the deleted fibers after shrinking
a single smooth open of the input.
-/

namespace ZilberPink.Coordinates.RankOneProducts

open Set Function Topology AffinePrincipal
noncomputable section
variable {B : ModelObj} (hb : B.M.StableOverAlgebraics) {Y : Subvariety B.X} (n : ℕ)

structure SweepChart (Y : Subvariety B.X) where
  piece : SmoothPiece B Y
  stable : piece.B.M.StableOverAlgebraics
  act : ∀ σ x, piece.val (stable.act σ x) = hb.act σ (piece.val x)
  j : Fin piece.B.n
  chart : ∀ x, piece.B.M.rep x j ≠ 0
  offset : Fin piece.B.n → ℕ
  avoids : ∀ i x, (fun _ => piece.B.M.chart j x i) ∈ region (rationalMap 1 (Amplify.cut (offset i) n))

theorem exists_sweepChart (hY : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) :
    Nonempty (SweepChart hb n Y) := by
  let G := B.M.goodCoordinates (Y : Set B.X) (Order.height Y).toNat
  obtain ⟨x,hx,hx'⟩ := B.M.exists_goodCoordinates Y
  obtain ⟨j,hj⟩ : ∃ j, B.M.rep x j ≠ 0 := by
    by_contra! h
    exact B.M.nonzero x (funext h)
  choose b h using fun i : Fin B.n => Amplify.exists_offset n (fun _ => B.M.chart j x i)
  let U := {y | B.M.rep y j ≠ 0 ∧ ∀ i, (fun _ => B.M.chart j y i) ∈ region (rationalMap 1 (Amplify.cut (b i) n))}
  have ho : IsOpen U := by
    let P (i : Fin B.n) := MvPolynomial.rename (fun _ => i) (rationalMap 1 (Amplify.cut (b i) n))
    let D (i : Fin B.n) := {y | B.M.rep y j ≠ 0 → MvPolynomial.eval (B.M.chart j y) (P i) = 0}
    have hd (i) : IsClosed (D i) := B.M.isClosed_chart_equation j _
    have he : U = {y | B.M.rep y j ≠ 0} ∩ ⋂ i, (D i)ᶜ := by
      ext y
      simp only [U, D, P, mem_inter_iff, mem_setOf_eq, mem_compl_iff, mem_iInter, MvPolynomial.eval_rename,
        comp_def, region]
      exact and_congr_right fun hy => forall_congr' fun _ => not_congr (imp_iff_right hy).symm
    rw [he]
    exact (B.M.isOpen_chartDomain j).inter (isOpen_iInter_of_finite fun i => (hd i).isOpen_compl)
  have hU (σ : ArithmeticAut) : MapsTo (hb.act σ) U U := by
    rintro y ⟨hy,hz⟩
    obtain ⟨hy',he⟩ := hb.chart_act σ hy
    refine ⟨hy',fun i => (Amplify.mem ..).mpr fun t => ?_⟩
    obtain ⟨h₀,h₁⟩ := (Amplify.mem ..).mp (hz i) t
    have hv : Amplify.val (b i) t (fun _ => B.M.chart j (hb.act σ y) i) =
        σ (Amplify.val (b i) t (fun _ => B.M.chart j y i)) := by
      simp only [Amplify.val, he, comp_apply, map_add, map_intCast]
    rw [hv]
    exact ⟨by simpa using σ.injective.ne h₀, by simpa using σ.injective.ne h₁⟩
  have hy (σ) : MapsTo (hb.act σ) (Y : Set B.X) Y := image_subset_iff.mp (hb.image_eq_of_definedOverAlgebraics hY σ).subset
  let O : Spread.OpenModel B hb Y :=
    ⟨G ∩ U,(B.M.isOpen_goodCoordinates _ _).inter ho,⟨x,⟨hx,hj,h⟩,hx'⟩,
      fun σ _ v => ⟨⟨hb.mapsTo_goodCoordinates hy _ σ v.1.1,hU σ v.1.2⟩,hy σ v.2⟩,fun _ v => v.1.1⟩
  let P : SmoothPiece B Y := ⟨O.obj,O.val,O.regular,O.same.isEmbedding,O.U,O.isOpen,Subtype.range_val⟩
  exact ⟨⟨P,O.stable,O.act_val,j,fun y => y.property.1.2.1,b,fun i y => y.property.1.2.2 i⟩⟩

end
end ZilberPink.Coordinates.RankOneProducts
