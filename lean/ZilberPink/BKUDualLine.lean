import ZilberPink.BKUDualComparison
import ZilberPink.BKUDualBranch

/-!
# Filtered correspondences between two punctured lines

A single change of basis in the moving adjoints works on the
whole disk germ. Its center avoids any prescribed polynomial
zero set that does not contain the given subvariety.
-/

namespace ZilberPink.Coordinates.Variation
open AffineLine PlaneVariation Set Filter
open scoped Topology
noncomputable section

variable {P Q : Finset ℂ} {r s : ℕ} (V : Variation (model P) r) (W : Variation (model Q) s)
    (hw : W.weight = V.weight) {x : Space P} {y : Space Q}
    (D : V.MonodromySplit (smooth P) x) (E : W.MonodromySplit (smooth Q) y)
    (hv : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy x)))
    (hw' : NoProperRationalIdeal (lieSpace (W.rational_algebraicMonodromy y)))
    {Y : Subvariety ((model P).Product (model Q))}
    (h₁ : ((model P).regular_fst (model Q)).imageClosure Y = whole (Space P))
    (h₂ : ((model P).regular_snd (model Q)).imageClosure Y = whole (Space Q))
    (hr : (V.productSum W hw).data.a Y < (V.productSum W hw).data.a (whole _))

include hv hw' h₁ h₂ hr in
theorem dual_line_mem (q : MvPolynomial (Fin 2) ℂ)
    (hq : ∃ t ∈ (Y : Set ((model P).Product (model Q))), MvPolynomial.eval ![coord t.fst,coord t.snd] q ≠ 0) :
    ∃ (u : Space P) (v : Space Q) (g : ℂ → ℂ) (T : Vec D.s ≃ₗ[ℂ] Vec E.s),
      MvPolynomial.eval ![coord u,coord v] q ≠ 0 ∧ AnalyticAt ℂ g (coord v) ∧
      g (coord v) = coord u ∧ deriv g (coord v) ≠ 0 ∧
      ∀ᶠ t in 𝓝 (coord v), g t ∉ P ∧ t ∉ Q ∧
        (⟨line P (g t),line Q t⟩ : (model P).Product (model Q)) ∈ (Y : Set _) ∧ ∀ p : ℤ,
        T '' step D.moving.variation.label (D.moving.variation.H u (line P (g t))) p =
        step E.moving.variation.label (E.moving.variation.H v (line Q t)) p := by
  let A := ClosedFamily.plane P
  let B := ClosedFamily.plane Q
  obtain ⟨S⟩ := (A.product B).exists_smoothPiece Y
  obtain ⟨u,c,hu,h₀,hc,ha,hd,hc'⟩ := DualLie.branch S h₁ h₂ (DualLie.closed_zeros P Q q) (not_subset.mpr hq)
  obtain ⟨T,hT⟩ := dual_comparison (A:=A) (B:=B) V W hw D E hv hw' h₁ h₂ hr S u
  let a := (S.val u).fst
  let b := (S.val u).snd
  let g := fun t => coord (S.val (c t)).fst
  have hg : g (coord b) = coord a := congrArg (fun z => coord (S.val z).fst) h₀
  refine ⟨a,b,g,T,hu,ha,hg,hd,?_⟩
  have hh : Tendsto (S.B.M.point ∘ c) (𝓝 (coord b)) (𝓝 (S.B.M.point u)) := by
    simpa only [Function.comp_apply,h₀] using hc.tendsto
  have huv : ∀ᶠ w in 𝓝 (S.B.M.point u), ∀ p : ℤ,
      T '' step D.moving.variation.label (D.moving.variation.H a (S.val (S.B.M.value w)).fst) p =
        step E.moving.variation.label (E.moving.variation.H b (S.val (S.B.M.value w)).snd) p :=
    (S.B.M.eventually_point_iff _ _).mpr hT
  filter_upwards [hh.eventually huv,hc'] with t ht he
  have hf : line P (g t) = (S.val (c t)).fst := line_coord _
  have hk : line Q t = (S.val (c t)).snd := (congrArg (line Q) he).symm.trans (line_coord _)
  have hmem := (S.range_val.subset (mem_range_self (c t))).2
  rw [hf,hk]
  exact ⟨coord_notMem _,he ▸ coord_notMem _,hmem,ht⟩

include hv hw' h₁ h₂ hr in
theorem dual_line (q : MvPolynomial (Fin 2) ℂ)
    (hq : ∃ t ∈ (Y : Set ((model P).Product (model Q))), MvPolynomial.eval ![coord t.fst,coord t.snd] q ≠ 0) :
    ∃ (u : Space P) (v : Space Q) (g : ℂ → ℂ) (T : Vec D.s ≃ₗ[ℂ] Vec E.s),
      MvPolynomial.eval ![coord u,coord v] q ≠ 0 ∧ AnalyticAt ℂ g (coord v) ∧
      g (coord v) = coord u ∧ deriv g (coord v) ≠ 0 ∧
      ∀ᶠ t in 𝓝 (coord v), ∀ p : ℤ,
        T '' step D.moving.variation.label (D.moving.variation.H u (line P (g t))) p =
        step E.moving.variation.label (E.moving.variation.H v (line Q t)) p := by
  obtain ⟨u,v,g,T,hn,ha,h₀,hd,he⟩ := V.dual_line_mem W hw D E hv hw' h₁ h₂ hr q hq
  exact ⟨u,v,g,T,hn,ha,h₀,hd,he.mono fun _ h => h.2.2.2⟩

end
end ZilberPink.Coordinates.Variation
