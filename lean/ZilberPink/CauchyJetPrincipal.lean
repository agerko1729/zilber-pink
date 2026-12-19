import ZilberPink.CauchyJetSection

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

theorem numerator_read :
    FrameTaylor.read d (fun t => A.numerator ρ x v ((M.S.A.chart x).lift ((M.π x).val+t))) = v := by
  rw [read_congr (A.numerator_branch ρ x v x)]
  simp only [sub_self,zero_add]
  have hg (b : Bool) (i j) : AnalyticAt ℂ (fun t => A.germ ρ x b t i j) 0 := A.register_analytic ρ x b i j
  have he := multiply_read (hg true) (polynomial_at (A.initial ρ x v) 0)
    (analytic_mulVec (hg false) (polynomial_at v 0)) (read_polynomial (A.initial ρ x v))
  rw [he]
  refine (read_congr (.of_forall fun t => ?_)).trans (read_polynomial v)
  have hi : A.germ ρ x true t * A.germ ρ x false t = 1 := by
    let y := (M.S.A.chart x).lift ((M.π x).val+t)
    change permute ℂ ρ (A.value y) * permute ℂ ρ (A.inverse y) = 1
    rw [← map_mul,A.right,map_one]
  rw [Matrix.mulVec_mulVec,hi,Matrix.one_mulVec]

def meromorphic (y : M.Ω) := ((M.π y).val - (M.π x).val)⁻¹ ^ d • A.numerator ρ x v y

/-- The entire principal part at x is the prescribed polynomial
divided by the d-th power of the centered coordinate. -/
theorem prescribed_principal_part (i : I) :
    ∃ r : ℂ → ℂ, AnalyticAt ℂ r 0 ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ),
      along M x (fun y => A.meromorphic ρ x v y i) t = t⁻¹ ^ d * polynomial v t i + r t := by
  let T := M.S.A.chart x
  let f := along M x (fun y => A.numerator ρ x v y i)
  have hf : AnalyticAt ℂ f 0 :=
    ((A.numerator_controlled ρ x v i).analytic x).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  have hc (j : Fin d) : OrbitDescent.Jet.coeff f j = v (j,i) := congrFun (A.numerator_read ρ x v) (j,i)
  obtain ⟨r,hr,he⟩ := hf.exists_eq_sum_add_pow_mul d
  have hu (z) : f z = polynomial v z i + z^d*r z := by
    rw [he,← Fin.sum_univ_eq_sum_range]
    simp only [smul_eq_mul]
    unfold polynomial
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hc]
    unfold OrbitDescent.Jet.coeff
    ring
  have ht : Tendsto (fun t : ℂ => (M.π x).val+t) (𝓝[≠] 0) (𝓝 (M.π x).val) := by
    simpa using (((continuous_const (y := (M.π x).val)).add continuous_id).tendsto (0:ℂ)).mono_left nhdsWithin_le_nhds
  refine ⟨r,hr,?_⟩
  filter_upwards [ht.eventually (T.open_domain.eventually_mem (T.project (M.S.A.mem x))),
    self_mem_nhdsWithin] with t ht hn
  change t ≠ 0 at hn
  change ((M.π (T.lift ((M.π x).val+t))).val - (M.π x).val)⁻¹^d * f t = _
  rw [show (M.π (T.lift ((M.π x).val+t))).val = _ from T.proj _ ht,add_sub_cancel_left,hu,
    mul_add,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hn)]

theorem cauchyTransport_numerator (y : M.Ω) (l : ℕ) :
    (A.cauchyTransport ρ x y d l).mulVec v =
      (shift I (M.π y).val (M.π x).val l d).mulVec
        (FrameTaylor.read l (fun t => A.numerator ρ x v ((M.S.A.chart y).lift ((M.π y).val+t)))) := by
  rw [A.cauchyTransport_apply,read_congr (A.numerator_branch ρ x v y),shift_read]
  rfl

end Frame
end
end ZilberPink.ArithmeticFrame
