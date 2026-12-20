import ZilberPink.ComparisonOrbitHeight
import ZilberPink.ComparisonOrbitLegendre
import ZilberPink.ComparisonOrbitControl

/-!
# The arithmetic point estimate in an arbitrary integral elliptic sum

Only rationally related non-CM factors with distinct algebraic
modular invariants require a determinant budget. The hypotheses
do not impose arithmetic descent on the period maps.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM UpperCharts Factors
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {I : Type} [Finite I] {V : Variation M r} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem cost_of_algebraic_matches (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hw : V.weight = 1)
    (U : I → UpperCharts M) (hU : ∀ x, MarkedBlocks V Q x (fun i => (U i).value x x)) :
    ∃ (N : ℕ → ℕ → ℕ) (k : ℕ), ∀ x, Chow.DefinedOverAlgebraics M.chow {x} →
      ∀ b, AlgebraicMatches U x b → let c := max (pointBudget M x) b
        V.MarkedBasisBound Q x (fun m j => c^N m j) ∧ ∀ Z : Subvariety X, x ∈ (Z : Set X) →
          V.dimPointLie x = V.data.g Z → V.intrinsicHeight Z ≤ c^k := by
  obtain ⟨d,hd,hc⟩ := control_of_algebraic_matches U hs hM
  obtain ⟨N,hN⟩ := bases_of_control (M:=M) r
  let t := fun m j => d*N m j
  obtain ⟨k,hk⟩ := height_of_bases V Q t
  refine ⟨t,k,fun x hx b hb => ?_⟩
  let a := max b (pointBudget M x ^ d)
  let c := max (pointBudget M x) b
  have hh := two_le_pointBudget M x
  have h₂ : 2 ≤ c := hh.trans (le_max_left ..)
  have ha : 2 ≤ a := (hh.trans (Nat.le_self_pow hd.ne' _)).trans (le_max_right ..)
  have he : a ≤ c^d := max_le ((le_max_right ..).trans (Nat.le_self_pow hd.ne' _))
    (Nat.pow_le_pow_left (le_max_left ..) _)
  have hg : V.MarkedBasisBound Q x (fun m j => c^t m j) := by
    apply (hN hw (hU x) ha (hc x hx b hb)).mono
    intro m j
    unfold t
    rw [pow_mul]
    exact Nat.pow_le_pow_left he _
  exact ⟨hg,fun _ h₁ h₃ => hk h₁ h₃ h₂ hg⟩

theorem DeterminantBound.algebraic_matches (h : DeterminantBound) (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (U : I → UpperCharts M) :
    ∃ d : ℕ, 0 < d ∧ ∀ x, Chow.DefinedOverAlgebraics M.chow {x} → AlgebraicMatches U x (pointBudget M x ^ d) := by
  obtain ⟨k,hk⟩ := h.match_of_invariants
  choose t ht using fun i => hM.algebraic_value_budget ((U i).isClosed_jValue_graph hs)
  obtain ⟨a,ha⟩ := Finite.exists_le t
  refine ⟨(a+1)*k+1,by omega,fun x hx i j hi hj _ hn hr => ?_⟩
  let b := pointBudget M x
  have hb : 2 ≤ b := two_le_pointBudget M x
  have hc (l) (hl : IsAlgebraic ℚ ((U l).jValue x)) : Cost ((U l).jValue x) (b^(a+1)) :=
    Cost.mono (ht l x hx hl) (Nat.pow_le_pow_right (by omega) ((ha l).trans (Nat.le_succ _)))
  have hp l := (U l).pos x x ((U l).covers x)
  have hm := hk (hb.trans (Nat.le_self_pow (Nat.succ_ne_zero a) _)) (hp i) (hp j) hn (hc i hi) (hc j hj) hr
  rw [← pow_mul] at hm
  exact hm.mono (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))

theorem DeterminantBound.bases (h : DeterminantBound) (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hw : V.weight = 1) (U : I → UpperCharts M) (hU : ∀ x, MarkedBlocks V Q x (fun i => (U i).value x x)) :
    ∃ N : ℕ → ℕ → ℕ, ∀ x, Chow.DefinedOverAlgebraics M.chow {x} →
      V.MarkedBasisBound Q x (fun m j => pointBudget M x ^ N m j) := by
  obtain ⟨a,ha,hc⟩ := h.algebraic_matches hs hM U
  obtain ⟨N,_,hN⟩ := cost_of_algebraic_matches hs hM hw U hU
  refine ⟨fun m j => a*N m j,fun x hx => ?_⟩
  have hh := (hN x hx _ (hc x hx)).1
  rw [max_eq_right (Nat.le_self_pow ha.ne' _)] at hh
  simpa only [pow_mul] using hh

theorem point_height_of_bases (N : ℕ → ℕ → ℕ) {A : Set X}
    (h : ∀ x ∈ A, Chow.DefinedOverAlgebraics M.chow {x} →
      V.MarkedBasisBound Q x (fun m j => pointBudget M x ^ N m j)) : V.ArithmeticPointHeightBound A := by
  obtain ⟨k,hk⟩ := height_of_bases V Q N
  exact ⟨k,fun x hx he => hk (Set.mem_singleton x) (CM.maximal_at_singleton V x) (two_le_pointBudget M x) (h x hx he)⟩

variable {k : ℕ} {W : Fin k → Variation M 2} (h : ∀ i, (W i).IsElliptic)

theorem ellipticSum_cost (hs : M.Smooth) (hM : M.StableOverAlgebraics) :
    ∃ (Q : Matrix (Fin (ellipticSum h).r) (Fin (ellipticSum h).r) ℚ) (U : Fin k → UpperCharts M)
      (N : ℕ → ℕ → ℕ) (t : ℕ), (∀ x, MarkedBlocks (ellipticSum h).V Q x (fun i => (U i).value x x)) ∧
      ∀ x, Chow.DefinedOverAlgebraics M.chow {x} → ∀ b, AlgebraicMatches U x b →
        let c := max (pointBudget M x) b
        (ellipticSum h).V.MarkedBasisBound Q x (fun m j => c^N m j) ∧
        (ellipticSum h).V.intrinsicHeight (M.pointsOf (fun _ => x) 0) ≤ c^t := by
  obtain ⟨Q,U,hU⟩ := sum_marked_blocks h hs
  obtain ⟨N,t,ht⟩ := cost_of_algebraic_matches hs hM (ellipticSum h).weight U hU
  refine ⟨Q,U,N,t,hU,fun x hx b hb => ?_⟩
  obtain ⟨hh,h₀⟩ := ht x hx b hb
  exact ⟨hh,h₀ _ (Set.mem_singleton x) (CM.maximal_at_singleton _ x)⟩

theorem ellipticSum_height_of_determinants (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hb : DeterminantBound) :
    (ellipticSum h).V.ArithmeticPointHeightBound Set.univ := by
  obtain ⟨Q,U,hU⟩ := sum_marked_blocks h hs
  obtain ⟨N,hN⟩ := hb.bases hs hM (ellipticSum h).weight U hU
  exact point_height_of_bases N (fun x _ => hN x)

end
end ZilberPink.Legendre.IsogenyHeight
