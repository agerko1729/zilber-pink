import ZilberPink.FrameTaylorTransport

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open FrameTaylor RiemannCover
namespace Frame
variable {I J G : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [Group G] [Finite G]
    {P : Finset ℂ} {n : ℕ} {M : Model P n} {D : Deck M G} {h : M.IsArithmetic}
    (A : Frame D h) (ρ : G →* Equiv.Perm I) (τ : G →* Equiv.Perm J)
    (i : I → J) (he : ∀ g j, i (ρ g j) = τ g (i j))

def restrict (i : I → J) {d : ℕ} (v : Modes J d → ℂ) : Modes I d → ℂ := fun j => v (j.1,i j.2)

include he in
private theorem restrict_action (u : MonoidAlgebra ℂ G) (v : J → ℂ) :
    (permute ℂ ρ u).mulVec (v ∘ i) = (permute ℂ τ u).mulVec v ∘ i := by
  letI := Fintype.ofFinite G
  have hh (g) (j) : i ((ρ g)⁻¹ j) = (τ g)⁻¹ (i j) := by rw [← map_inv,← map_inv,he]
  rw [permute_sum,permute_sum,Matrix.sum_mulVec,Matrix.sum_mulVec]
  funext j
  simp only [Matrix.smul_mulVec,Matrix.permMatrix_mulVec,comp_apply,Finset.sum_apply,Pi.smul_apply,hh]

include he in
/-- On every invariant copy of the register, transport is independent
of the other copies. In particular one can fix any spectator index. -/
theorem transport_restrict (x y : M.Ω) (d l : ℕ) (v : Modes J d → ℂ) :
    (A.cauchyTransport ρ x y d l).mulVec (restrict i v) =
      restrict i ((A.cauchyTransport τ x y d l).mulVec v) := by
  let p := (M.π x).val
  let q := (M.π y).val
  let V := FrameTaylor.read d (fun t => (A.germ τ x false t).mulVec (polynomial v t))
  let W := FrameTaylor.read l (fun t => (A.germ τ y true t).mulVec (polynomial V (q-p+t)))
  have hu (z : M.Ω) (b : Bool) (t s : ℂ) (w : Modes J d → ℂ) :
      (A.germ ρ z b t).mulVec (polynomial (restrict i w) s) =
        (A.germ τ z b t).mulVec (polynomial w s) ∘ i :=
    restrict_action ρ τ i he _ (polynomial w s)
  have hV : FrameTaylor.read d (fun t => (A.germ ρ x false t).mulVec (polynomial (restrict i v) t)) = restrict i V := by
    simp only [hu]
    rfl
  have hW : FrameTaylor.read l (fun t => (A.germ ρ y true t).mulVec (polynomial (restrict i V) (q-p+t))) = restrict i W := by
    simp only [hu]
    rfl
  rw [A.cauchyTransport_apply,A.cauchyTransport_apply,hV,hW]
  rfl

end Frame
end
end ZilberPink.ArithmeticFrame
