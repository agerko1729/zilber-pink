import ZilberPink.HeckeLiftRoots
import ZilberPink.TriangleCuspEquations

/-!
# Period charts over a pair of modular coordinates
-/

namespace ZilberPink.Legendre.HeckeLift

open Set Function Filter Coordinates HeckeDrive AffineLine
open TriangleCusp (js exists_j_relation)
open scoped Topology
noncomputable section

private theorem move {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) :
    ∃ p : Param, 0 < p.1 ∧ run p x = y := by
  let u := y.im / x.im
  refine ⟨(u,y.re-u*x.re,0),div_pos hy hx,?_⟩
  have h : u*x.im = y.im := div_mul_cancel₀ _ hx.ne'
  apply Complex.ext <;> simp [run,Complex.mul_re,Complex.mul_im,h]

theorem exists_disks {x y : ℂ} (hx : 0 < x.im) (hy : 0 < y.im)
    {P : ℂ × ℂ → Prop} (hP : ∀ᶠ u in 𝓝 (x,y), P u) :
    ∃ (U V : Set ℂ) (A : Set Param), IsOpen U ∧ U.Nonempty ∧ IsPreconnected U ∧ IsOpen V ∧ Convex ℝ V ∧
      IsOpen A ∧ A.Nonempty ∧ (∀ p ∈ A, 0 < p.1 ∧ MapsTo (run p) U V) ∧
      (∀ z ∈ U, 0 < z.im) ∧ (∀ w ∈ V, 0 < w.im) ∧ ∀ t ∈ U ×ˢ V, P t := by
  obtain ⟨p,hp,hp'⟩ := move hx hy
  obtain ⟨B,hB,C,hC,hBC⟩ := mem_nhds_prod_iff.mp hP
  have hh {x : ℂ} (hx : 0 < x.im) : ∀ᶠ z in 𝓝 x, 0 < z.im :=
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hx)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem hC (hh hy))
  let V := Metric.ball y r
  have hc : ContinuousAt (fun t : Param × ℂ => run t.1 t.2) (p,x) := by
    have he : 1 + (p.2.2:ℂ)*x ≠ 0 := HeckeDrive.den_ne _ hx
    unfold run
    fun_prop
  have he : ∀ᶠ t : Param × ℂ in 𝓝 (p,x), run t.1 t.2 ∈ V :=
    hc.eventually (Metric.isOpen_ball.mem_nhds (hp'.symm ▸ Metric.mem_ball_self hr))
  obtain ⟨R,hR,D,hD,hRD⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨A,hA,ho,ha⟩ := mem_nhds_iff.mp (inter_mem hR (continuous_fst.continuousAt.eventually (lt_mem_nhds hp)))
  obtain ⟨s,hs,hs'⟩ := Metric.mem_nhds_iff.mp (inter_mem hB (inter_mem hD (hh hx)))
  exact ⟨Metric.ball x s,V,A,Metric.isOpen_ball,⟨x,Metric.mem_ball_self hs⟩,(convex_ball _ _).isPreconnected,
    Metric.isOpen_ball,convex_ball _ _,ho,⟨p,ha⟩,fun q hu => ⟨(hA hu).2,fun z hv => hRD (show (q,z) ∈ R ×ˢ D from ⟨(hA hu).1,(hs' hv).2.1⟩)⟩,
    fun _ hu => (hs' hu).2.2,fun _ hv => (hr' hv).2,fun _ ht => hBC ⟨(hs' ht.1).1,(hr' ht.2).1⟩⟩

variable {S : ModelObj} {f : Fin 4 → S.X → Space twice} {Y : Subvariety S.X}

def pair (f : Fin 4 → S.X → Space twice) (t : S.X) : Vec 2 := ![js f t 0,js f t 1]

theorem relation (hf : ∀ i, S.M.RegularInCharts Factors.line.M (f i)) (hd : sdim Y ≤ 2) (i : Fin 4) :
    ∃ p : Polynomial (PrimeChart.Pol 2), p ≠ 0 ∧ ∀ x ∈ (Y : Set S.X), p.eval₂ (MvPolynomial.eval (pair f x)) (js f x i) = 0 := by
  let e : Fin 3 → Fin 4 := ![i,0,1]
  obtain ⟨p,hp,he⟩ := exists_j_relation (f := f ∘ e) (fun j => hf (e j)) (by omega : sdim Y < 3)
  let A := MvPolynomial.finSuccEquiv ℂ 2
  refine ⟨A p,(map_ne_zero_iff _ A.injective).mpr hp,fun x hx => ?_⟩
  have hk := he _ hx
  have ht : js (f ∘ e) x = Fin.cons (js f x i) (pair f x) := by funext j;fin_cases j <;> rfl
  rw [ht,←A.symm_apply_apply p,PrimeChart.eval_cons] at hk
  exact hk

structure Chart (f : Fin 4 → S.X → Space twice) (Y : Subvariety S.X) where
  U : Set ℂ
  V : Set ℂ
  A : Set Param
  openU : IsOpen U
  neU : U.Nonempty
  connU : IsPreconnected U
  openV : IsOpen V
  convexV : Convex ℝ V
  openA : IsOpen A
  neA : A.Nonempty
  maps : ∀ p ∈ A, 0 < p.1 ∧ MapsTo (run p) U V
  posU : ∀ z ∈ U, 0 < z.im
  posV : ∀ w ∈ V, 0 < w.im
  m : ℕ
  branch : Fin m → ℂ × ℂ → ℂ
  analytic : ∀ i, AnalyticOnNhd ℂ (branch i) (U ×ˢ V)
  positive : ∀ i t, t ∈ U ×ˢ V → 0 < (branch i t).im
  covers : ∀ t ∈ U ×ˢ V, ∀ x ∈ (Y : Set S.X), pair f x = ![value t.1,value t.2] →
    ∀ k : Fin 4, k = 2 ∨ k = 3 → ∃ i, value (branch i t) = js f x k

theorem exists_chart (hf : ∀ i, S.M.RegularInCharts Factors.line.M (f i)) (hd : sdim Y ≤ 2) :
    Nonempty (Chart f Y) := by
  obtain ⟨p,hp,he⟩ := relation hf hd 2
  obtain ⟨q,hq,hk⟩ := relation hf hd 3
  obtain ⟨u,hu,m,F,hF,hF'⟩ := exists_modular_roots (mul_ne_zero hp hq)
  let t : ℂ × ℂ → Vec 2 := fun z => ![z.1,z.2]
  have ht (z) : AnalyticAt ℂ t z := analyticAt_pi_iff.mpr (by
    intro i
    fin_cases i
    · exact analyticAt_fst
    · exact analyticAt_snd)
  have h₀ : t (u 0,u 1) = u := by funext i;fin_cases i <;> rfl
  have h := (ht (u 0,u 1)).continuousAt
  rw [ContinuousAt,h₀] at h
  obtain ⟨U,V,A,ho,hn,hc,hv,hd',ha,ha',hs,hu',hv',he'⟩ :=
    exists_disks (hu 0) (hu 1) (h.eventually (hF.eventually_analyticAt.and hF'))
  refine ⟨⟨U,V,A,ho,hn,hc,hv,hd',ha,ha',hs,hu',hv',m,fun i z => F (t z) i,
    fun i z hz => analyticAt_pi_iff.mp ((he' _ hz).1.comp (ht z)) i,fun i _ hz => (he' _ hz).2.1 i,?_⟩⟩
  intro z hz x hx hh k hK
  apply (he' _ hz).2.2
  have hj : modular (t z) = pair f x := by rw [hh];funext i;fin_cases i <;> rfl
  rw [hj,Polynomial.eval₂_mul]
  rcases hK with rfl | rfl
  · rw [he _ hx,zero_mul]
  rw [hk _ hx,mul_zero]

end
end ZilberPink.Legendre.HeckeLift
