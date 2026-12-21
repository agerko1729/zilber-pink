import ZilberPink.BKUTransferInitial
import ZilberPink.BKUTransferObstruction

/-!
# One equation for filtered correspondences on moving common summands
-/

namespace ZilberPink.CurveMatch

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian
open scoped Matrix.Norms.Frobenius
variable {r n : ℕ} {P Q : Finset ℂ} {A : ℂ → Mat r} {B : ℂ → Mat n}

open AffineLine PlaneVariation DiskFlow Retract
variable {V : Variation (model P) r} {W : Variation (model Q) n}
    {U : Realization V A} {Z : Realization W B} {x : Space P} {y : Space Q}
    {i : Fin n} {j : Fin r} {g : ℂ → ℂ} {L : Rect n r} {R : Rect r n}
    (hu : FlatForm.Adapted U (fun _ => 1)) (hz : FlatForm.Adapted Z (fun _ => 1))

theorem combine {I J : Type} [Fintype J] (u : Fin 2 → I) (D : J → Set (I → ℂ))
    (h : ∀ k, Thin u (D k)) :
    ∃ q : MvPolynomial (Fin 2) ℂ, q ≠ 0 ∧ ∀ k w, w ∈ D k → MvPolynomial.eval (w ∘ u) q = 0 := by
  classical
  unfold Thin at h
  choose p hp he using h
  refine ⟨∏ k, p k, Finset.prod_ne_zero_iff.mpr (fun k _ => hp k),fun k w hw => ?_⟩
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (he k w hw)

include hz in
theorem thin_supported (U : Realization V A) (ha : Regular P A) (hb : Regular Q B)
    {z : Space Q} (hs : W.FullMonodromyLie (smooth Q) z) (hij : W.label i < V.label j) :
    Thin Sum.inl (supported U Z i j) := by
  by_contra hn
  obtain ⟨w,⟨x,y,u,L,R,rfl,hg,h₀,hh,hp,hN,hE,hc,hd,hD⟩,v,hv,he,hm⟩ := arc Sum.inl Sum.inl_injective hn
  obtain ⟨S,hS,ht⟩ := transfer_obstruction ha hb (fun _ ht => U.analytic_connection ht)
    (coord_notMem x) (coord_notMem y) (FlatForm.analytic_frame U x) (FlatForm.analytic_frame Z y)
    (U.equation_near x) (Z.equation_near y) (Z.analytic_connection (coord_notMem y))
    hij hE hg.continuousAt h₀ hh hp hN hD hv he (by
      filter_upwards [hm] with t h
      exact ⟨fun p hp' => h.1 p (fun w hw => hp' w (supported_subset hij hw)),h.2⟩)
  have hl := Z.le_one_of_supported_symmetry hz hs y (L*R) hE hc S ht hS
  omega

/-- Uniform in the two flat linear maps and the analytic graph.
The comparison maps need only preserve the filtrations. Their
composite on the second space must be a moving projection
with projected filtered rank at least two and must
commute with the generic group. -/
theorem exists_transfer_polynomial (V : Variation (model P) r) (W : Variation (model Q) n)
    {B : ℂ → Mat n} (Z : Realization W B) (hb : Regular Q B) (hz : FlatForm.Adapted Z (fun _ => 1))
    (z : Space Q) (hs : W.FullMonodromyLie (smooth Q) z) :
    ∃ q : MvPolynomial (Fin 2) ℂ, q ≠ 0 ∧
      ∀ (x : Space P) (y : Space Q) (g : ℂ → ℂ) (L : Rect n r) (R : Rect r n),
      AnalyticAt ℂ g (coord y) → g (coord y) = coord x →
      (∀ᶠ t in 𝓝 (coord y), ∀ p : ℤ,
        (L.mulVec '' step V.label (V.H x (line P (g t))) p ⊆ step W.label (W.H y (line Q t)) p) ∧
        (R.mulVec '' step W.label (W.H y (line Q t)) p ⊆ step V.label (V.H x (line P (g t))) p)) →
      (L*R)*(L*R) = L*R → (∀ T ∈ W.genericGroup y, Commute (L*R) T) →
      2 ≤ CurveSymmetry.supportRank W y (L*R) →
      Z.conjugation y (L*R) (coord y) * B (coord y) * Z.conjugation y (L*R) (coord y) ∉ parabolicSpace W.label 1 →
      MvPolynomial.eval ![coord x,coord y] q = 0 := by
  classical
  obtain ⟨A,U,ha,_,hu⟩ := V.exists_regular_realization
  let J := {ij : Fin n × Fin r // W.label ij.1 < V.label ij.2}
  have ht (k : J) := thin_supported hz U ha hb hs k.property
  obtain ⟨q,hq,he⟩ := combine Sum.inl _ ht
  refine ⟨q,hq,fun x y g L R hg h₀ hh hE hc hd hD => ?_⟩
  obtain ⟨i,j,M,hij,hm⟩ := transfer_pivot hu hz hg h₀ hh ⟨hE,hc,hd,hD⟩
  exact he ⟨(i,j),hij⟩ (state (coord x) (coord y) M) hm

end
end ZilberPink.CurveMatch
