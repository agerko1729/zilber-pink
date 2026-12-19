import ZilberPink.ABIMeasure
import ZilberPink.ABISite
import ZilberPink.ABIClear

/-!
# Low polynomial equations for the active order filtration

For fixed degree and order the rows are polynomials in the
affine coordinates. Their specializations at the representative
test all coefficient vectors, also when the monomial restrictions
are linearly dependent.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Precision Locus MvPolynomial Separation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {n r : ℕ} {s : Finset (Fin (n+r*r))} {p : ℕ → PolyField (n+r*r)} {R : Rows n r}

theorem Probe.matrix_kernel (b : Probe s p R) {G : Set (Mat r)} (hG : RationalGroup G)
    (hm : ∀ᶠ t in 𝓝 0, b.φ t ∈ G) (ha : AnalyticAt ℂ b.φ 0) (d j : ℕ) (x : exponentSet (r*r) d → ℂ) :
    (∑ i, x i • monomialOn G d i) ∈ vanishing (pullback G d b.φ) j ↔ (b.matrix d j).mulVec x = 0 := by
  let T := tests (pullback G d b.φ) (pullback_analytic hG hm ha) (axes s) j
  have h : T (∑ i, x i • monomialOn G d i) = (b.matrix d j).mulVec x := by
    ext w
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [b.matrix_entry hG hm,mul_comm]; rfl
  rw [← ker_tests (pullback G d b.φ) (pullback_analytic hG hm ha) (axes s) (axes_surjective s),LinearMap.mem_ker]
  exact congrArg (· = 0) h |>.to_iff

end
end ZilberPink.Coordinates.Jets

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative

open Filter Precision Separation MvPolynomial Jets
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} {D : V.ArithmeticPatch L}
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}
    (P : D.Representative I u g y z)

local notation "ν" => n+r*r

theorem exists_low_jet_equations (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) (hc : P.Contained) (l j : ℕ) :
    ∃ A : ℕ → Matrix (Tests ν j) (exponentSet (r*r) l) (JetRing ν), LowMatrix I u A ∧
      ∀ᶠ a in (I : Filter ℕ), ∀ v : exponentSet (r*r) l → ℂ,
        (∑ i, v i • monomialOn (P.jetGroup a) l i) ∈ vanishing (Jets.pullback (P.jetGroup a) l (P.jetMap a)) j ↔
          ((A a).map (eval (z a))).mulVec v = 0 := by
  obtain ⟨R,hR⟩ := Jets.exists_rows D
  obtain ⟨A,B,hA,_,he⟩ := JetFamily.clear_matrix hu.2
    (Probe.low_matrix (s := P.N.s) (R := R) hu.2 P.N.system.low l j)
  refine ⟨A,hA,?_⟩
  filter_upwards [P.valid_charts hM hu hy hc R hR,P.N.system.zero,P.jetGroup_dimension hs hM hu hy] with a h hz hG v
  obtain ⟨h,ha,hm⟩ := h _ _ (P.N.chart a) hz rfl
  let Q : Probe P.N.s P.N.p R := ⟨a,z a,P.N.chart a,P.jetMap a,h⟩
  obtain ⟨hG,_⟩ := hG
  obtain ⟨hb,he⟩ := he Q
  change (A a).map (eval (z a)) = eval (z a) (B a) • Q.matrix l j at he
  rw [he,Matrix.smul_mulVec,smul_eq_zero,or_iff_right hb]
  exact Q.matrix_kernel hG hm ha l j v

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative
