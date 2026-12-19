import ZilberPink.CuspSymmetryTuple
import ZilberPink.TensorLogCusp

/-!
# Local analytic equations for stabilizer tests on a powered crossing chart
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open JointCusp PeriodSymmetry CuspSymmetry Twist ComplexGerms
open scoped Matrix.Norms.Elementwise

variable {X : Type} [TopologicalSpace X] {n k d r c : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {f : Vec k × Vec d → X}

/-- The forward implication uses the principal branch. In the reverse direction
    a single branch works for the whole tuple and the analytic test. -/
theorem Variation.PowerCusp.symmetry_zeros (P : V.PowerCusp f) (hk : 0 < k)
    {Γ : Subgroup (RationalChange r)} (hQ : Γ ≤ isometries (V.Q P.center)) (hI : ∀ e ∈ Γ, e.integral)
    {test : (Vec k × Vec d) → (Fin c → Mat r) → Prop} (ht : AnalyticTest test) :
    ∃ A : Set (Vec k × Vec d), ZerosAt A 0 ∧ ∀ᶠ x in 𝓝 0, divisor x ≠ 0 →
      (Good V.label P.H P.N Γ test x (lifts x.1) → x ∈ A) ∧
      (x ∈ A → ∃ z, down z = x.1 ∧ Good V.label P.H P.N Γ test x z) := by
  obtain ⟨D,K,hD,h⟩ := exists_code V.weight V.label (V.polarized P.center P.center (V.covers P.center)).nondegenerate
  obtain ⟨J,hj,S,hs⟩ := P.same_tensor_pencil 2 1
  obtain ⟨F,hF⟩ := S.exists_unwinds hj hk
  let v := fun E : Family Γ c => code V.weight D E.val
  let L := fun (E : Family Γ c) y t => test y (untwist P.N E.val t)
  have hl (E : Family Γ c) (x) (z u : Vec k)
      (he : ∀ i, (action J (-z)).mulVec (v E i) = (action J (-u)).mulVec (v E i)) :
      L E x z ↔ L E x u := by
    unfold L
    rw [untwist_eq _ _ P.logs hD hs he]
  obtain ⟨A,hA,ha⟩ := S.projection_test v L hj hF hk (family_injective hD) K
    (fun E i => (h.family hQ hI E i).1) (fun E i => (h.family hQ hI E i).2.1)
    (fun E => ht.untwisted P.logs E.val) hl
  refine ⟨A,hA,?_⟩
  filter_upwards [ha,all_branches] with x ha hb hx
  have hc (z : Vec k) (hz : down z = x.1) : tupleTest v L _ _ x z ↔ Good V.label P.H P.N Γ test x z :=
    h.tuple_iff hQ hI (P.pencils.marked _ (hb hx z hz)).1
  refine ⟨fun he => (ha hx).1 ((hc _ (down_lifts (divisor_ne.mp hx))).mpr he),fun he => ?_⟩
  obtain ⟨z,hz,hv⟩ := (ha hx).2 he
  exact ⟨z,hz,(hc z hz).mp hv⟩

end
end ZilberPink.Coordinates
