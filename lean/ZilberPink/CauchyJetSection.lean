import ZilberPink.CauchyJetAction

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open CauchyJet RiemannCover FrameTaylor
namespace Frame
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G] [Finite G]
    {D : Deck M G} {h : M.IsArithmetic} (A : Frame D h)
    {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
    (x : M.Ω) {d : ℕ} (v : Modes I d → ℂ)

def initial := FrameTaylor.read d (fun t => (A.germ ρ x false t).mulVec (polynomial v t))

/-- The global numerator of the section with the given principal part. -/
def numerator (y : M.Ω) :=
  (A.register ρ true y).mulVec (polynomial (A.initial ρ x v) ((M.π y).val - (M.π x).val))

omit [Finite G] in
theorem numerator_action (g : G) (y : M.Ω) :
    A.numerator ρ x v (D.act g y) = A.numerator ρ x v y ∘ ((ρ g)⁻¹ : Equiv.Perm I) := by
  unfold numerator
  rw [show M.π (D.act g y) = M.π y from (D.arrow g).proj y]
  have he : A.register ρ true (D.act g y) = (ρ g)⁻¹.permMatrix ℂ * A.register ρ true y := by
    change permute ℂ ρ (A.value (D.act g y)) = _ * permute ℂ ρ (A.value y)
    rw [A.action,map_mul]
    simp [permute]
  rw [he,← Matrix.mulVec_mulVec,Matrix.permMatrix_mulVec]

theorem numerator_controlled (i : I) : M.S.Controlled (fun y => A.numerator ρ x v y i) := by
  letI := Fintype.ofFinite G
  let u : M.Ω → Option G → ℂ := fun y a => a.elim (M.π y).val (A.value y).coeff
  have hu (g) : M.S.Controlled (fun y => u y g) := by
    cases g with
    | none => exact M.S.controlled_z
    | some g => exact (A.good g).controlled
  let V := A.initial ρ x v
  let p : MvPolynomial (Option G) ℂ := ∑ g, MvPolynomial.X (some g) *
    ∑ j : Fin d, (MvPolynomial.X none - MvPolynomial.C (M.π x).val)^j.val * MvPolynomial.C (V (j,(ρ g)⁻¹ i))
  have he (y) : A.numerator ρ x v y i = MvPolynomial.eval (u y) p := by
    change (permute ℂ ρ (A.value y)).mulVec _ i = _
    rw [permute_sum,Matrix.sum_mulVec]
    simp only [Matrix.smul_mulVec,Matrix.permMatrix_mulVec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,comp_apply,
      polynomial,p,map_sum,map_mul,map_sub,map_pow,MvPolynomial.eval_X,MvPolynomial.eval_C]
    rfl
  rw [funext he]
  exact Sheets.Controlled.polynomial hu p

omit [Finite G] in
theorem numerator_branch (y : M.Ω) :
    (fun t => A.numerator ρ x v ((M.S.A.chart y).lift ((M.π y).val+t))) =ᶠ[𝓝 0]
      fun t => (A.germ ρ y true t).mulVec (polynomial (A.initial ρ x v) ((M.π y).val-(M.π x).val+t)) := by
  let T := M.S.A.chart y
  have ht : Tendsto (fun t : ℂ => (M.π y).val+t) (𝓝 0) (𝓝 (M.π y).val) := by
    simpa using ((continuous_const (y := (M.π y).val)).add continuous_id).tendsto (0:ℂ)
  filter_upwards [ht.eventually (T.open_domain.eventually_mem (T.project (M.S.A.mem y)))] with t ht
  unfold numerator
  rw [show (M.π (T.lift ((M.π y).val+t))).val = _ from T.proj _ ht,add_sub_right_comm]
  rfl

end Frame
end
end ZilberPink.ArithmeticFrame
