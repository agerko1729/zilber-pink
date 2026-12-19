import ZilberPink.RiemannArithmeticNatural
import ZilberPink.RiemannArithmeticField

namespace ZilberPink.RiemannCover

open PathCover Function Set Filter
open scoped Topology
noncomputable section

variable {P Q R : Finset ℂ} {n m : ℕ}

variable {M : Model P n} {N : Model P m}

theorem Model.IsArithmetic.fixed {z : punctured P} (h : M.IsArithmetic) (hz : IsAlgebraic ℚ z.val)
    (σ : ArithmeticAut) (y : M.layer z) : (h.conjugate σ).map y.val = y.val := by
  apply M.F.pos_inj
  rw [(h.conjugate σ).pos]
  exact funext fun i => σ.fix (h.layer hz y i)

theorem Arrow.equivariant (H : Arrow M N) [ConnectedSpace M.Ω]
    (h : M.IsArithmetic) (k : N.IsArithmetic) (σ : ArithmeticAut) (y : M.Ω) :
    H.map ((h.conjugate σ).map y) = (k.conjugate σ).map (H.map y) := by
  have hs : ((fun t : ℕ => (t:ℂ)) ⁻¹' (P : Set ℂ)).Finite :=
    P.finite_toSet.preimage Nat.cast_injective.injOn
  obtain ⟨t,ht⟩ := hs.exists_notMem
  let z : punctured P := ⟨t,ht⟩
  have hz : IsAlgebraic ℚ z.val := isAlgebraic_nat t
  let u := Classical.arbitrary M.Ω
  obtain ⟨i,_⟩ := M.S.list_surj (rfl : M.π u = M.π u)
  let x : M.layer z := ⟨_,M.S.list_proj z i⟩
  let J := H.conjugate (h.conjugate σ) (k.conjugate σ)
  have he : J.map x.val = H.map x.val := by
    have hh := H.conjugate_map (h.conjugate σ) (k.conjugate σ) x.val
    rw [h.fixed hz σ x] at hh
    exact hh.trans (k.fixed hz σ (H.layer x))
  have hJ := N.S.cover.eq_of_comp_eq J.continuous H.continuous
    (funext fun a => (J.proj a).trans (H.proj a).symm) x.val he
  exact (congrFun hJ _).symm.trans (H.conjugate_map (h.conjugate σ) (k.conjugate σ) y)

namespace Arrow
variable (H : Arrow M N)

def joint : M.S.CoordinatesOn (n+m) where
  v x := Fin.append (M.F.v x) (N.F.v (H.map x))
  controlled i := by
    induction i using Fin.addCases with
    | left i => simpa only [Fin.append_left] using M.F.controlled i
    | right j =>
      simp only [Fin.append_right]
      exact H.controlled (N.F.controlled j)
  separates x y he hv := M.F.separates x y he (funext fun i => by
    simpa only [Fin.append_left] using congrFun hv (Fin.castAdd m i))

theorem joint_arithmetic [ConnectedSpace M.Ω] (h : M.IsArithmetic) (k : N.IsArithmetic) :
    (Model.of H.joint).IsArithmetic := by
  intro σ x
  change M.Ω at x
  refine ⟨(h.conjugate σ).map x,funext fun i => ?_⟩
  change H.joint.pos _ i = σ (H.joint.pos x i)
  cases i using Fin.cases with
  | zero => exact (h.conjugate σ).proj x
  | succ i =>
    change Fin.append (M.F.v _) (N.F.v (H.map ((h.conjugate σ).map x))) i =
      σ (Fin.append (M.F.v x) (N.F.v (H.map x)) i)
    rw [H.equivariant h k σ]
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left,Fin.append_left]
      exact congrFun ((h.conjugate σ).pos x) i.succ
    | right j =>
      rw [Fin.append_right,Fin.append_right]
      exact congrFun ((k.conjugate σ).pos (H.map x)) j.succ

theorem arithmetic_graph [ConnectedSpace M.Ω] (h : M.IsArithmetic) (k : N.IsArithmetic) :
    ∃ F : Finset (PrimeChart.Pol (n+m+1)), (∀ p ∈ F, ∀ i, IsAlgebraic ℚ (p.coeff i)) ∧
      ∀ v : Fin (n+m+1) → ℂ, (∃ x, Fin.cons (M.π x).val (Fin.append (M.F.v x) (N.F.v (H.map x))) = v) ↔
        v 0 ∈ punctured P ∧ ∀ p ∈ F, MvPolynomial.eval v p = 0 := by
  haveI : ConnectedSpace (Model.of H.joint).Ω := inferInstanceAs (ConnectedSpace M.Ω)
  exact (H.joint_arithmetic h k).equations

end Arrow

end
end ZilberPink.RiemannCover
