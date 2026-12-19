import ZilberPink.FrameTaylorRegister
import ZilberPink.ArithmeticFrameRegister

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open RiemannCover
namespace Frame
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G] [Finite G]
    {D : Deck M G} {h : M.IsArithmetic} (A : Frame D h)
    {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
    (T : Energy.PlaneChart M.S.A.proj)

/-- Both lifts are read in the same flat chart. -/
def localMatrix (a : ℂ) (b : Bool) (t : ℂ) := A.register ρ b (T.lift (a+t))

theorem localMatrix_analytic (a : ℂ) (b : Bool) (t : ℂ) (ht : a+t ∈ T.domain) (i j : I) :
    AnalyticAt ℂ (fun z => A.localMatrix ρ T a b z i j) t := by
  let x := T.lift (a+t)
  have he : (M.π x).val = a+t := T.proj _ ht
  have hu : AnalyticAt ℂ (fun z : ℂ => z-t) t := analyticAt_id.sub analyticAt_const
  have hv := (A.register_analytic ρ x b i j).comp_of_eq hu (sub_self _)
  refine hv.congr ?_
  have hh := (M.S.A.chart x).agree T (M.S.A.mem x) (T.mem ht)
  change (M.S.A.chart x).lift =ᶠ[𝓝 (M.π x).val] T.lift at hh
  rw [he] at hh
  filter_upwards [((continuous_const (y := a)).add continuous_id).tendsto t |>.eventually hh] with z hz
  change A.register ρ b ((M.S.A.chart x).lift ((M.π x).val + (z-t))) i j = _
  change (M.S.A.chart x).lift (a+z) = T.lift (a+z) at hz
  rw [he,show a+t+(z-t) = a+z by ring,hz]
  rfl

omit [Finite G] in
theorem localMatrix_coeff (x : M.Ω) (hx : x ∈ T.region) (b : Bool) (i j : I) (k : ℕ) :
    OrbitDescent.Jet.coeff (fun z => A.localMatrix ρ T (M.π x).val b z i j) k = A.jet ρ x b k i j := by
  have ht : Tendsto (fun t : ℂ => (M.π x).val + t) (𝓝 0) (𝓝 (M.π x).val) := by
    simpa using ((continuous_const (y := (M.π x).val)).add continuous_id).tendsto (0:ℂ)
  have he : (fun z => A.localMatrix ρ T (M.π x).val b z i j) =ᶠ[𝓝 0]
      along M x (fun y => A.register ρ b y i j) := by
    filter_upwards [ht.eventually (T.agree _ hx (M.S.A.mem x))] with z hz
    exact congrArg (fun y => A.register ρ b y i j) hz
  unfold jet OrbitDescent.Jet.coeff
  rw [he.iteratedDeriv_eq k]

omit [Finite G] in
theorem localMatrix_inverse (p q t : ℂ) :
    A.localMatrix ρ T q true ((p-q)+t) * A.localMatrix ρ T p false t = 1 := by
  unfold localMatrix
  rw [show q+(p-q+t) = p+t by ring]
  change permute ℂ ρ (A.value (T.lift (p+t))) * permute ℂ ρ (A.inverse (T.lift (p+t))) = 1
  rw [← map_mul,A.right,map_one]

end Frame
end
end ZilberPink.ArithmeticFrame
