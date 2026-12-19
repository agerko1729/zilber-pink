import ZilberPink.FrameTaylorCenters
import ZilberPink.ArithmeticFrameOperator

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open RiemannCover FrameTaylor OrbitDescent.Jet
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G] [Finite G]
    {D : Deck M G} {h : M.IsArithmetic} {I : Type} [Fintype I] [DecidableEq I]

theorem Regular.analytic {f : M.Ω → ℂ} (hf : Regular M f) (h : M.IsArithmetic) (x : M.Ω) :
    AnalyticAt ℂ (along M x f) 0 := by
  obtain ⟨p,q,hq,hp⟩ := hf x
  let a := fun y => ev M y p
  let b := fun y => ev M y q
  have h₁ : AnalyticAt ℂ (along M x a) 0 := (Good.polynomial (Good.coord h) p).along x
  have h₂ : AnalyticAt ℂ (along M x b) 0 := (Good.polynomial (Good.coord h) q).along x
  have hb : along M x b 0 ≠ 0 := (along_zero M x b).trans_ne hq
  refine (h₁.div h₂ hb).congr ?_
  filter_upwards [h₂.continuousAt.eventually_ne hb] with t ht
  exact (div_eq_iff ht).mpr (hp _)

namespace Frame
variable (A : Frame D h) (ρ : G →* Equiv.Perm I) (x : M.Ω) (b : Bool)

def register (y : M.Ω) := permute ℂ ρ (cond b (A.value y) (A.inverse y))

def jet (k : ℕ) : Matrix I I ℂ :=
  fun i j => coeff (along M x (fun y => A.register ρ b y i j)) k

omit [Finite G] in
theorem register_sum [Fintype G] (i j : I) :
    along M x (fun y => A.register ρ b y i j) = fun t =>
      ∑ g, (ρ g)⁻¹.permMatrix ℂ i j * along M x (A.coefficient (b,g)) t := by
  funext t
  simp only [along,register,permute_sum,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  cases b <;> exact mul_comm _ _

theorem register_analytic (i j : I) : AnalyticAt ℂ (along M x (fun y => A.register ρ b y i j)) 0 := by
  letI := Fintype.ofFinite G
  rw [register_sum]
  exact Finset.analyticAt_fun_sum _ fun g _ => analyticAt_const.mul ((A.coefficient_regular _).analytic h x)

omit [Finite G] in
theorem jet_sum [Fintype G] (k : ℕ) (i j : I) :
    A.jet ρ x b k i j = ∑ g, (ρ g)⁻¹.permMatrix ℂ i j * coeff (along M x (A.coefficient (b,g))) k := by
  unfold jet
  rw [register_sum]
  have ha (g) : AnalyticAt ℂ (fun t => (ρ g)⁻¹.permMatrix ℂ i j * along M x (A.coefficient (b,g)) t) 0 :=
    analyticAt_const.mul ((A.coefficient_regular _).analytic h x)
  unfold coeff
  rw [iteratedDeriv_fun_sum (fun g _ => (ha g).contDiffAt),Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by rw [iteratedDeriv_const_mul_field,mul_div_assoc]

theorem clears_jet {L : FieldOfConstants} {N : ℕ}
    (hx : ∀ i, IntegralAt L N (along M x (A.coefficient i))) (k : ℕ) (i j : I) :
    Clears L N (k+1) (A.jet ρ x b k i j) := by
  letI := Fintype.ofFinite G
  rw [jet_sum]
  refine Clears.sum _ fun g _ => ?_
  change Clears _ _ _ ((if _ then 1 else 0) * _)
  split
  · rw [one_mul];exact hx _ _
  · simp [Clears]

end Frame
end
end ZilberPink.ArithmeticFrame
