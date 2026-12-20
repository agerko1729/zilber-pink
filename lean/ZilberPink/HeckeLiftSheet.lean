import ZilberPink.HeckeLiftChart
import ZilberPink.DisjointCuspDivisors
import ZilberPink.PeriodRationalCofinite

/-!
# The cofinite image of a correspondence curve
-/

namespace ZilberPink.Legendre.HeckeLift

open Set Function Coordinates AffineLine TriangleCusp DisjointCusp Factors CM.HeckeDegree
open PeriodSquare (plane Plane)
noncomputable section

def projected (x : PeriodSquare.Plane) : (target 2).X := into (jpair x)

theorem projected_regular : PeriodSquare.M.RegularInCharts (target 2).M projected := by
  let f : Fin 2 → plane.X → Space twice := ![fun x => x.fst,fun x => x.snd]
  have hf : ∀ i, plane.M.RegularInCharts line.M (f i) := by
    intro i
    fin_cases i
    · exact line.M.regular_fst line.M
    exact line.M.regular_snd line.M
  have he : projected = into ∘ js f := by
    funext x
    apply congrArg into
    funext i
    fin_cases i <;> rfl
  rw [he]
  exact regular_js hf

theorem sheet_subset {D : Set (target 2).X} (hD : IsClosed D) {C : Subvariety Plane}
    (hC : (C : Set Plane) ⊆ projected ⁻¹' D) {n : ℕ} (hn : 0 < n) (hh : ¬ (hit C n).Countable)
    {z : ℂ} (hz : 0 < z.im) : into (sheet n z) ∈ D := by
  let M := (target 2).M
  letI := M.t1
  let t := into (sheet n z)
  by_contra h
  have h₀ : ∃ x ∈ (ZilberPink.point t : Set (target 2).X), M.rep x (0 : Fin 3) ≠ 0 :=
    ⟨t,rfl,AffinePrincipal.nonzero _ _⟩
  obtain ⟨p,hp,he⟩ := M.exists_chart_separator h₀ hD (fun h' => h (h' rfl))
  let F := fun v : Vec 2 => MvPolynomial.eval (Fin.cons 1 v) p
  have ha : AnalyticOnNhd ℂ (F ∘ sheet n) {z | 0 < z.im} := by
    intro u hu
    have hi : ∀ i : Fin 3, AnalyticAt ℂ (fun s => (Fin.cons 1 (sheet n s) : Vec 3) i) u := by
      intro i
      refine Fin.cases analyticAt_const (fun j => ?_) i
      simpa only [Fin.cons_succ] using analyticAt_pi_iff.mp (sheet_analytic hn hu) j
    exact AnalyticAt.aeval_mvPolynomial hi _
  have ht (u : Vec 2) : M.chart (0 : Fin 3) (into u) = Fin.cons 1 u := AffinePrincipal.chart_into _ _
  have hk (x : Plane) (hx : x ∈ (C : Set Plane)) : F (jpair x) = 0 := by
    have h' := he (projected x) (hC hx) (AffinePrincipal.nonzero _ _)
    rwa [projected,ht] at h'
  apply hp
  apply (M.mem_chartPrime _ _ h₀ _).mpr
  rintro x (rfl : x = t) _
  rw [show t = into (sheet n z) from rfl,ht]
  exact sheet_extension hh ha hk z hz

variable {S : ModelObj} {f : Fin 4 → S.X → Space twice} {Z : Subvariety S.X}

def Carries (f : Fin 4 → S.X → Space twice) (Z : Subvariety S.X) (n : ℕ) : Prop :=
  0 < n ∧ (∀ x ∈ (Z : Set S.X), CM.Correspondence n (js f x 0) (js f x 1)) ∧
    ∃ A : Set ℂ, A.Finite ∧ ∀ z : ℂ, 0 < z.im → sheet n z 0 ∉ A → sheet n z ∈ pair f '' (Z : Set S.X)

private theorem cofinite_sheet {g : S.X → Plane} (π : S.M.RegularInCharts PeriodSquare.M g) (hZ : sdim Z ≤ 1)
    {n : ℕ} (hn : 0 < n) (hc' : ¬ (hit (π.imageClosure Z) n).Countable) :
    ∃ A : Set ℂ, A.Finite ∧ ∀ z : ℂ, 0 < z.im → sheet n z 0 ∉ A → sheet n z ∈ (jpair ∘ g) '' (Z : Set S.X) := by
  let h := projected_regular.comp π
  let C := h.imageClosure Z
  have he : (π.imageClosure Z : Set Plane) ⊆ projected ⁻¹' (C : Set (target 2).X) :=
    closure_minimal (by rintro _ ⟨x,hx,rfl⟩;exact subset_closure ⟨x,hx,rfl⟩)
      (C.isClosed.preimage projected_regular.continuous)
  let b := fun x : (target 2).X => (AffinePrincipal.back 1 x).val
  have hb (u : Vec 2) : b (into u) = u := by simp [b,into,AffinePrincipal.back_into]
  have hout := h.finite_omitted_of_image_dim Z ((h.sdim_imageClosure_le Z).trans hZ)
  refine ⟨_,hout.image (fun x => b x 0),fun z hz hne => ?_⟩
  have ht := sheet_subset C.isClosed he hn hc' hz
  have hh : into (sheet n z) ∈ (projected ∘ g) '' (Z : Set S.X) := by
    by_contra hk
    exact hne ⟨_,⟨ht,hk⟩,congrFun (hb _) _⟩
  obtain ⟨x,hx,he'⟩ := hh
  change into (jpair (g x)) = into (sheet n z) at he'
  exact ⟨x,hx,(hb _).symm.trans ((congrArg b he').trans (hb _))⟩

private theorem pair_as_comp : jpair ∘ edge f 0 1 = pair f := by
  funext x
  simp only [Function.comp_apply,jpair,edge,pair,js]

private theorem on_degree {n : ℕ} {x : S.X} (h : edge f 0 1 x ∈ PeriodSquare.atDet n) :
    CM.Correspondence n (js f x 0) (js f x 1) := h

theorem exists_carries (π : S.M.RegularInCharts PeriodSquare.M (edge f 0 1)) (hZ : sdim Z ≤ 1)
    (hd : sdim (π.imageClosure Z) = 1)
    (hm : ∀ x ∈ (π.imageClosure Z : Set Plane), PeriodMatch (coord x.fst) (coord x.snd)) :
    ∃ n, Carries f Z n := by
  obtain ⟨n,hn,hc,hc'⟩ := exists_sheet (C:=π.imageClosure Z) hd hm
  have hh (x) (hx : x ∈ (Z : Set S.X)) : edge f 0 1 x ∈ (π.imageClosure Z : Set Plane) :=
    subset_closure ⟨x,hx,rfl⟩
  have he := cofinite_sheet π hZ hn hc'
  rw [pair_as_comp] at he
  exact ⟨n,hn,fun x hx => on_degree (hc (hh x hx)),he⟩

end
end ZilberPink.Legendre.HeckeLift
