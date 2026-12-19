import ZilberPink.GramLeakScalar
import ZilberPink.CauchyJetPrincipal

namespace ZilberPink.GramLeak

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover FrameTaylor Matrix
variable {P : Finset ℂ} {n : ℕ} {M : Model P n}
    {G : Type} [Group G] [Finite G] {D : ArithmeticFrame.Deck M G} {h : M.IsArithmetic}
    (A : ArithmeticFrame.Frame D h) {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
    (x y : M.Ω) (d l : ℕ)

def raw : Matrix (Modes I l) (Modes I d) ℂ :=
  series (A.jet ρ y true) l * shift I (M.π x).val (M.π y).val d l * series (A.jet ρ x false) d

theorem raw_read (v : Modes I d → ℂ) :
    (raw A ρ x y d l).mulVec v =
      FrameTaylor.read l (fun t => A.numerator ρ x v ((M.S.A.chart y).lift ((M.π y).val+t))) := by
  have hx (i j) : AnalyticAt ℂ (fun t => A.germ ρ x false t i j) 0 := A.register_analytic ρ x false i j
  have hy (i j) : AnalyticAt ℂ (fun t => A.germ ρ y true t i j) 0 := A.register_analytic ρ y true i j
  have he : (series (A.jet ρ x false) d).mulVec v = A.initial ρ x v := by
    have he := series_read _ _ hx (CauchyJet.polynomial_at v 0) d
    rw [read_polynomial] at he
    exact he
  rw [CauchyJet.read_congr (A.numerator_branch ρ x v y),raw,← mulVec_mulVec,← mulVec_mulVec,he,shift_read]
  exact series_read _ _ hy (fun i => polynomial_analytic _ i _) l

/-- Taylor modes of the meromorphic extension, in the affine coordinate. -/
def extension : Matrix (Modes I l) (Modes I d) ℂ :=
  mult I (fun t => ((M.π y).val - (M.π x).val + t)⁻¹ ^ d) l * raw A ρ x y d l

theorem extension_read (hp : (M.π y).val ≠ (M.π x).val) (v : Modes I d → ℂ) :
    (extension A ρ x y d l).mulVec v =
      FrameTaylor.read l (fun t => A.meromorphic ρ x v ((M.S.A.chart y).lift ((M.π y).val+t))) := by
  let p := (M.π x).val
  let q := (M.π y).val
  let T := M.S.A.chart y
  have hb : AnalyticAt ℂ (fun t => q-p+t) 0 := analyticAt_const.add analyticAt_id
  have ha : AnalyticAt ℂ (fun t => (q-p+t)⁻¹^d) 0 := (hb.inv (by simpa using sub_ne_zero.mpr hp)).pow d
  have hu (i) : AnalyticAt ℂ (fun t => A.numerator ρ x v (T.lift (q+t)) i) 0 :=
    ((A.numerator_controlled ρ x v i).analytic y).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  have ht : Tendsto (fun t : ℂ => q+t) (𝓝 0) (𝓝 q) := by
    simpa using ((continuous_const (y := q)).add continuous_id).tendsto (0:ℂ)
  rw [extension,← mulVec_mulVec,raw_read,mult_read ha hu]
  refine CauchyJet.read_congr ?_
  filter_upwards [ht.eventually (T.open_domain.eventually_mem (T.project (M.S.A.mem y)))] with t ht
  unfold ArithmeticFrame.Frame.meromorphic
  rw [show (M.π (T.lift (q+t))).val = _ from T.proj _ ht,add_sub_right_comm]

omit [Finite G] in
theorem transport_extension (hp : (M.π y).val ≠ (M.π x).val) :
    A.cauchyTransport ρ x y d l =
      shift I (M.π y).val (M.π x).val l d *
        (mult I (fun t => ((M.π y).val-(M.π x).val+t)^d) l * extension A ρ x y d l) := by
  let a := (M.π y).val-(M.π x).val
  have hb : AnalyticAt ℂ (fun t => a+t) 0 := analyticAt_const.add analyticAt_id
  have hn : a+0 ≠ 0 := by simpa using sub_ne_zero.mpr hp
  have he : mult I (fun t => (a+t)^d) l * mult I (fun t => (a+t)⁻¹ ^ d) l = 1 := by
    refine mult_cancel (hb.pow d) ((hb.inv hn).pow d) ?_ l
    filter_upwards [hb.continuousAt.eventually_ne hn] with t ht
    simp [ht]
  rw [extension,← Matrix.mul_assoc (mult _ _ _),he,Matrix.one_mul]
  simp only [ArithmeticFrame.Frame.cauchyTransport,transport,raw,Matrix.mul_assoc]

end
end ZilberPink.GramLeak
