import ZilberPink.AARGraph

/-!
# Rational expressions for the additional coordinates

On the frame bundle the relative flag frame is the inverse
moving frame times the regular de Rham flag frame.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

def RepresentsBase (w : Vec ν) : Prop :=
  M.chart L.j (L.g (L.q (FrameTuple.base n r w))) = FrameTuple.base n r w

theorem near_represents : M.Near x (fun y => RepresentsBase (L := L) (D.graph y)) := by
  refine L.recovers.mono fun y h => ?_
  simp only [RepresentsBase,graph,lift,FrameTuple.base_pack,(h (Set.mem_univ _)).2]

theorem rational_frame :
    ∃ A B : Fin (ν+r*r) → JetRing ν,
      (∀ i e, IsAlgebraic ℚ ((A i).coeff e)) ∧ (∀ i e, IsAlgebraic ℚ ((B i).coeff e)) ∧
      ∀ᶠ w in 𝓝 (D.graph x), RepresentsBase (L := L) w →
        ∀ i, eval w (A i) ≠ 0 ∧ eval w (A i) * D.extendFrame w i = eval w (B i) := by
  let p := FrameTuple.base d r
  let σ := fun v => D.c 0 + FrameTuple.matrix d r v
  let b := M.chart L.j ∘ L.g
  let z := fun v => FrameTuple.pack (b (p v)) (σ v)
  let F := fun v => D.c (p v) * D.S (p v)
  have hp : p 0 = 0 := rfl
  have hσ : σ 0 = D.c 0 := add_zero _
  have hap := FrameTuple.analytic_base d r 0
  have hb := L.plot.analytic_chart L.chart.self_of_nhds
  have hz : ContinuousAt z 0 := (FrameTuple.analytic_pack (hb.comp_of_eq hap hp)
    (fun i j => analyticAt_const.fun_add (FrameTuple.analytic_matrix d r _ i j))).continuousAt
  have hbase (i) : RegularOverAlgebraics z (fun t => b (p t) i) := by
    simpa only [z,FrameTuple.base_pack] using FrameTuple.regular_base n r z i
  have hF (i j) : RegularOverAlgebraics z (fun t => F t i j) :=
    (D.deRham.flagRegular i j).pullback hz (hp ▸ hap.continuousAt.tendsto) hbase
  have hreg (i j) : RegularOverAlgebraics z (fun t => σ t i j) := by
    simpa only [z,FrameTuple.matrix_pack] using FrameTuple.regular_matrix n r z i j
  have hinv := RegularOverAlgebraics.matrix_inv hreg hz (hσ.symm ▸ D.invertible)
  let e := fun t => FrameTuple.pack (z t) ((σ t)⁻¹ * F t)
  have he (i) : RegularOverAlgebraics z (fun t => e t i) := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simpa only [e,FrameTuple.pack,Fin.append_left,eval₂_X] using
        RegularOverAlgebraics.polynomial (z := z) (MvPolynomial.X k)
    simp only [e,FrameTuple.pack,Fin.append_right]
    exact RegularOverAlgebraics.matrix_mul (A := fun t => (σ t)⁻¹) hinv hF _ _
  choose B A h using he
  let ι := algebraMap (algebraicClosure ℚ ℂ) ℂ
  refine ⟨fun i => map ι (A i),fun i => map ι (B i),fun _ => Chow.algebraic_map _,
    fun _ => Chow.algebraic_map _,?_⟩
  let T := fun w => L.q (FrameTuple.base n r w)
  let U := fun w => FrameTuple.pack (T w) (FrameTuple.matrix n r w - D.c 0)
  have hT : AnalyticAt ℂ T (D.graph x) :=
    L.analytic.comp_of_eq (FrameTuple.analytic_base n r _) (FrameTuple.base_pack _ _)
  have hU : AnalyticAt ℂ U (D.graph x) := FrameTuple.analytic_pack hT
    (fun i j => (FrameTuple.analytic_matrix n r _ i j).fun_sub analyticAt_const)
  have hT₀ : T (D.graph x) = 0 := by simp only [T,graph,lift,FrameTuple.base_pack,L.origin]
  have hU₀ : U (D.graph x) = 0 := by
    unfold U
    rw [hT₀]
    simp only [graph,lift,FrameTuple.matrix_pack,L.origin,sub_self]
    exact FrameTuple.pack_base_matrix (n := d) (r := r) 0
  have hv := (hU₀ ▸ hU.continuousAt.tendsto).eventually (eventually_all.mpr h)
  have hc := (hT₀ ▸ hT.continuousAt.tendsto).eventually D.eventually_shift
  filter_upwards [hv,hc] with w hv hc hw i
  have ht : p (U w) = T w := FrameTuple.base_pack _ _
  have hh : σ (U w) = FrameTuple.matrix n r w := by simp only [σ,U,FrameTuple.matrix_pack,add_sub_cancel]
  have hg : z (U w) = w := by
    rw [show z (U w) = FrameTuple.pack (b (p (U w))) (σ (U w)) from rfl,ht,hh,
      show b (T w) = FrameTuple.base n r w from hw,FrameTuple.pack_base_matrix]
  have he : e (U w) = D.extendFrame w := by
    simp only [e,hg,hh,F,ht,extendFrame,marking,Matrix.mul_inv_rev]
    change FrameTuple.pack w (_ * (D.c (T w) * D.S (T w))) =
      FrameTuple.pack w (_ * (D.c (T w))⁻¹⁻¹ * D.S (T w))
    rw [Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hc.invertible),mul_assoc]
  obtain ⟨hn,hr⟩ := hv i
  rw [hg] at hn hr
  rw [he] at hr
  simp only [eval_map]
  exact ⟨hn,(mul_comm _ _).trans ((eq_div_iff hn).mp hr)⟩

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
