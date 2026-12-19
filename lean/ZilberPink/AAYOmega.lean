import ZilberPink.AAYBase

/-!
# Fixed polynomial rows for the differential off the graph

Clear a common denominator for the connection, allowing the
frame coordinates to vary independently of the base. Both
the rows and the denominator have algebraic coefficients.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

def parameter (w : Vec ν) : Vec d := L.q (FrameTuple.base n r w)

theorem parameter_zero : parameter (L := L) (D.graph x) = 0 := by
  simp only [parameter,graph,lift,FrameTuple.base_pack,L.origin]

theorem parameter_analytic : AnalyticAt ℂ (parameter (L := L)) (D.graph x) :=
  L.analytic.comp_of_eq (FrameTuple.analytic_base n r _) (FrameTuple.base_pack _ _)

def connectionRows (w : Vec ν) : Matrix (Fin (r*r)) (Fin ν) ℂ :=
  FrameTuple.omega (D.deRham.Γ (parameter (L := L) w)) (FrameTuple.matrix n r w)

theorem polynomial_connection :
    ∃ (A : Matrix (Fin (r*r)) (Fin ν) (JetRing ν)) (B : JetRing ν),
      (∀ i j e, IsAlgebraic ℚ ((A i j).coeff e)) ∧ (∀ e, IsAlgebraic ℚ (B.coeff e)) ∧
      ∀ᶠ w in 𝓝 (D.graph x), RepresentsBase (L := L) w →
        eval w B ≠ 0 ∧ A.map (eval w) = eval w B • D.connectionRows w := by
  let p := FrameTuple.base d r
  let σ := fun v => D.c 0 + FrameTuple.matrix d r v
  let b := M.chart L.j ∘ L.g
  let z := fun v => FrameTuple.pack (b (p v)) (σ v)
  have hp : p 0 = 0 := rfl
  have hap := FrameTuple.analytic_base d r 0
  have hb := L.plot.analytic_chart L.chart.self_of_nhds
  have hz : ContinuousAt z 0 := (FrameTuple.analytic_pack (hb.comp_of_eq hap hp)
    (fun i j => analyticAt_const.fun_add (FrameTuple.analytic_matrix d r _ i j))).continuousAt
  have hbase (i) : RegularOverAlgebraics z (fun t => b (p t) i) := by
    simpa only [z,FrameTuple.base_pack] using FrameTuple.regular_base n r z i
  have hΓ (k i j) : RegularOverAlgebraics z (fun t => D.deRham.Γ (p t) k i j) :=
    (D.deRham.connectionRegular k i j).pullback hz (hp ▸ hap.continuousAt.tendsto) hbase
  have hreg (i j) : RegularOverAlgebraics z (fun t => σ t i j) := by
    simpa only [z,FrameTuple.matrix_pack] using FrameTuple.regular_matrix n r z i j
  let R := fun t => FrameTuple.omega (D.deRham.Γ (p t)) (σ t)
  have hR (i j) : RegularOverAlgebraics z (fun t => R t i j) := by
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [R,FrameTuple.omega,Fin.append_left]
      exact RegularOverAlgebraics.matrix_mul (hΓ k) hreg _ _
    simp only [R,FrameTuple.omega,Fin.append_right]
    split
    · exact ⟨1,1,by simp⟩
    · exact ⟨0,1,by simp⟩
  let f := fun t (k : Option (Fin (r*r) × Fin ν)) => k.elim 1 (fun ij => R t ij.1 ij.2)
  have hf (k) : RegularOverAlgebraics z (fun t => f t k) := by
    cases k with
    | none => exact ⟨1,1,by simp [f]⟩
    | some ij => exact hR ij.1 ij.2
  obtain ⟨P,hP,h⟩ := RegularOverAlgebraics.cleared hf
  let A : Matrix (Fin (r*r)) (Fin ν) (JetRing ν) := fun i j => P (some (i,j))
  refine ⟨A,P none,fun _ _ => hP _,hP none,?_⟩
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
  filter_upwards [(hU₀ ▸ hU.continuousAt.tendsto).eventually h] with w h hw
  have ht : p (U w) = T w := FrameTuple.base_pack _ _
  have hh : σ (U w) = FrameTuple.matrix n r w := by simp only [σ,U,FrameTuple.matrix_pack,add_sub_cancel]
  have hg : z (U w) = w := by
    rw [show z (U w) = FrameTuple.pack (b (p (U w))) (σ (U w)) from rfl,ht,hh,
      show b (T w) = FrameTuple.base n r w from hw,FrameTuple.pack_base_matrix]
  obtain ⟨c,hc,he⟩ := h
  rw [hg] at he
  have h₀ : eval w (P none) = c := (he none).trans (mul_one _)
  rw [h₀]
  refine ⟨hc,Matrix.ext fun i j => ?_⟩
  change eval w (P (some (i,j))) = c * D.connectionRows w i j
  have hr : R (U w) = D.connectionRows w := by simp only [R,ht,hh]; rfl
  rw [← hr]
  exact he (some (i,j))

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
