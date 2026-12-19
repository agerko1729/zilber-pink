import ZilberPink.CauchyJetAction

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open CauchyJet FrameTaylor RiemannCover
namespace Frame
variable {I G : Type} [Group G] {d : ℕ}

def relabel (ρ : G →* Equiv.Perm I) (g : G) (v : Modes I d → ℂ) : Modes I d → ℂ :=
  fun i => v (i.1,(ρ g)⁻¹ i.2)

variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {D : Deck M G} {h : M.IsArithmetic}
    (A : Frame D h) [Finite G] [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)

omit [Finite G] in
private theorem poly_relabel (g : G) (v : Modes I d → ℂ) (z : ℂ) :
    polynomial (relabel ρ g v) z = ((ρ g)⁻¹.permMatrix ℂ).mulVec (polynomial v z) := by
  rw [Matrix.permMatrix_mulVec]
  rfl

/-- Arbitrary independent changes of lift only relabel the input
and output. This also applies to coincident parameters. -/
theorem transport_relabel (x y : M.Ω) (a b : G) (l : ℕ) (v : Modes I d → ℂ) :
    (A.cauchyTransport ρ (D.act a x) (D.act b y) d l).mulVec (relabel ρ a v) =
      relabel ρ b ((A.cauchyTransport ρ x y d l).mulVec v) := by
  let p := (M.π x).val
  let q := (M.π y).val
  let V := FrameTaylor.read d (fun t => (A.germ ρ x false t).mulVec (polynomial v t))
  let W := FrameTaylor.read l (fun t => (A.germ ρ y true t).mulVec (polynomial V (q-p+t)))
  have hV : FrameTaylor.read d (fun t => (A.germ ρ (D.act a x) false t).mulVec (polynomial (relabel ρ a v) t)) = V := by
    refine read_congr ?_
    filter_upwards [A.germ_action ρ a x] with t ht
    rw [poly_relabel,Matrix.mulVec_mulVec,ht.2]
  have hW : FrameTaylor.read l (fun t => (A.germ ρ (D.act b y) true t).mulVec (polynomial V (q-p+t))) =
      relabel ρ b W := by
    change _ = FrameTaylor.read l (fun t => (A.germ ρ y true t).mulVec (polynomial V (q-p+t)) ∘ ((ρ b)⁻¹ : Equiv.Perm I))
    refine read_congr ?_
    filter_upwards [A.germ_action ρ b y] with t ht
    rw [ht.1,← Matrix.mulVec_mulVec,Matrix.permMatrix_mulVec]
  rw [A.cauchyTransport_apply,A.cauchyTransport_apply,hV,
    show M.π (D.act a x) = M.π x from (D.arrow a).proj x,
    show M.π (D.act b y) = M.π y from (D.arrow b).proj y,hW]
  rfl

end Frame
end
end ZilberPink.ArithmeticFrame
