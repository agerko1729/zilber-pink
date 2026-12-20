import ZilberPink.SpinGraphParameter
import ZilberPink.SpinGraphMatrices
import ZilberPink.SpinGraphMatch

/-!
# A local algebraic branch for the flat systems
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

open AffineLine Filter PlaneVariation Legendre Infinitesimal
open scoped Topology Matrix.Norms.Frobenius

variable {P : Finset ℂ} {V : Variation (model P) 3} {A : ℂ → Mat 3} {B : ℂ → Mat 2}
    {C : Realization V A} {S : Realization usual.variation B} {i : Space P} {e : RationalChange 3}

theorem exists_branch (h : FlatForm.Adapted C (fun _ => 1)) (hS : FlatForm.Adapted S (fun _ => 1))
    (hw : V.weight = 0) (hs : Shape V.label) (hp : 0 < V.data.p (whole (Space P)))
    (he : SplitForm (e.pushPairing (V.Q i))) : Nonempty (Branch P twice A B) := by
  obtain ⟨j,hj⟩ := hs.top
  obtain ⟨f,b,g,hf,hb,hg,hm⟩ := exists_parameter h hw hs hj he
  let u := raySlope C i j g
  let G := fun t => C.C i t * g.v
  let H := S.C b
  have hv := conic_ray C i j g h hw hs hj hg
  have ht : 0 < (u (coord i)).im := by
    rw [show u (coord i) = _ from hm.self_of_nhds.2,hb,line_coord]
    exact usual.charts.pos b b (usual.charts.covers b)
  have hfr := frequently_moving h hw hs hj hg hp ht
  have h₁ : ∀ᶠ t in 𝓝 (coord i), (G t).det ≠ 0 ∧ LinearAt A G t := by
    filter_upwards [C.equation_near i] with t ht
    refine ⟨?_,(ht.2.mul_const _).congr_deriv (mul_assoc ..)⟩
    rw [show G t = C.C i t * g.v from rfl,det_mul]
    exact mul_ne_zero ht.1 g.reverse.det_left_ne_zero
  have h₂ : ∀ᶠ t in 𝓝 (coord b), (H t).det ≠ 0 ∧ LinearAt B H t := S.equation_near b
  have hlim : Tendsto f (𝓝 (coord i)) (𝓝 (coord b)) := hb ▸ hf.continuousAt.tendsto
  have hh : ∀ᶠ t in 𝓝 (coord i), t ∉ P ∧ f t ∉ twice ∧
      ((H (f t))⁻¹) 1 0 ≠ 0 ∧ tau (H (f t)) = u t ∧ Related j (G t) (H (f t)) ∧
      line P t ∈ V.patch i ∧ line twice (f t) ∈ usual.charts.patch b ∧
      axis (usual.charts.value b (line twice (f t))) ∈ piece V.label (g.l * V.H i (line P t)) 1 := by
    filter_upwards [P.finite_toSet.isClosed.isOpen_compl.mem_nhds (coord_notMem i),
      C.equation_near i,hm,hv,hlim.eventually (elliptic_ratio (U:=usual.charts) hS b)]
      with t hP hd ht hv hv'
    have hz := hv'.2.2.trans ht.2.symm
    refine ⟨hP,ht.1,hv'.2.1,hz,related_ray C i j g hd.1 hv.2.1 hv'.2.1 hz,hv.1,hv'.1,?_⟩
    rw [←ht.2];exact hv.2.2
  obtain ⟨x,hx,hfx,hG,hH,heq⟩ := (hfr.and_eventually (hf.eventually_analyticAt.and
    (h₁.eventually_nhds.and ((hlim.eventually h₂.eventually_nhds).and hh.eventually_nhds)))).exists
  let F := fun t => f (x+t)
  have hf₀ : F 0 = f x := congrArg f (add_zero x)
  have hF : AnalyticAt ℂ F 0 := hfx.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero x)
  have hshift := (FilteredLine.LineJet.translate x).eventually heq
  obtain ⟨p,hn,hp'⟩ := equation_of_axis hw hs hp hg (j:=b) (x:=x) hF (by
    filter_upwards [hshift] with t ht
    exact ⟨line P (x+t),line twice (f (x+t)),coord_line ht.1,coord_line ht.2.1,ht.2.2.2.2.2⟩)
  have hmove : deriv (fun t => tau (H (F t))) 0 ≠ 0 := by
    have he' : (fun t => tau (H (F t))) =ᶠ[𝓝 0] fun t => u (x+t) := hshift.mono fun _ ht => ht.2.2.2.1
    have hd := congrFun (iteratedDeriv_comp_const_add 1 u x) 0
    simp only [iteratedDeriv_one,add_zero] at hd
    rw [he'.deriv_eq,hd]
    exact hx
  have h₀ := heq.self_of_nhds
  rw [←hf₀] at hH h₀
  exact ⟨⟨x,j,G,H,F,p,h₀.1,h₀.2.1,hF,hn,hp',hG.mono (fun _ ht => ht.2),hH.mono (fun _ ht => ht.2),
    hG.self_of_nhds.1,hH.self_of_nhds.1,hshift.mono (fun _ ht => ht.2.2.2.2.1),h₀.2.2.1,hmove⟩⟩

end
end ZilberPink.Fuchsian.SpinSquare
