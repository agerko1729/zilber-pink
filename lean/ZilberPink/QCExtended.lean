import ZilberPink.QCDerivative
import ZilberPink.QCJacobian

/-!
# A rational trajectory over a chart with regular derivatives

Include the time variable and the exponential coordinates in
the state. The chain rule then expresses the whole velocity by
rational functions of that state.
-/

namespace ZilberPink.Separation.Curve

open MvPolynomial Specialization Filter
open scoped Topology

variable {n d : ℕ} {g : Point d → Point n}

def index (d : ℕ) (i : Fin n) : Fin (n+d+1) := (Fin.castAdd d i).succ

noncomputable def extended (g : Point d → Point n) (s z : ℂ) : Point (n+d+1) :=
  Fin.cons z (Fin.append (g (arc d s z)) (path d z))

@[simp] theorem extended_index (g : Point d → Point n) (s z : ℂ) :
    extended g s z ∘ index d = g (arc d s z) := by
  ext i
  simp only [extended,Function.comp_apply,index,Fin.cons_succ,Fin.append_left]

theorem analytic_extended (ha : AnalyticAt ℂ g 0) (s : ℂ) : AnalyticAt ℂ (extended g s) 0 := by
  apply analyticAt_pi_iff.mpr
  refine Fin.cases ?_ fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k
  · exact analyticAt_id
  · simp only [extended,Fin.cons_succ,Fin.append_left]
    exact (analyticAt_pi_iff.mp ha i).comp_of_eq (analytic_arc d s 0) (arc_zero d s)
  · simp only [extended,Fin.cons_succ,Fin.append_right]
    exact analyticAt_pi_iff.mp (analytic_path d 0) j

theorem algebraic_extended (hx : ∀ i, IsAlgebraic ℚ (g 0 i)) (s : ℂ) :
    ∀ i, IsAlgebraic ℚ (extended g s 0 i) := by
  refine Fin.cases ?_ fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k
  · exact isAlgebraic_zero
  · simpa only [extended,Fin.cons_succ,Fin.append_left,arc_zero] using hx i
  · simp [extended, isAlgebraic_one]

private noncomputable def speed (n : ℕ) (i : Fin d) : AlgPol (n+d+1) :=
  X (Fin.natAdd n i).succ * (-(↑(d+1) : AlgPol (n+d+1)) * X 0^d - (↑(i.val+1) : AlgPol (n+d+1)) * X 0^i.val)

private theorem value_speed (g : Point d → Point n) (s z : ℂ) (i : Fin d) :
    value (extended g s z) (speed n i) = velocity d z i := by
  rw [speed,map_mul,map_sub,map_mul,map_mul,map_neg,map_natCast,map_natCast,map_pow,map_pow]
  simp [value,extended,velocity]

private theorem value_index (g : Point d → Point n) (s z : ℂ) (p : AlgPol n) :
    value (extended g s z) (rename (index d) p) = value (g (arc d s z)) p := by
  simp only [value,coe_eval₂Hom,eval₂_rename,extended_index]

theorem RegularJacobian.exists_rational (hg : RegularJacobian g) (ha : AnalyticAt ℂ g 0) (s : ℚ) :
    ∃ F D, FollowsRational (extended g s) F D := by
  obtain ⟨q,p,hp⟩ := hg.common
  let D := rename (index d) q
  let c : AlgPol (n+d+1) := C (s : algebraicClosure ℚ ℂ)
  let F : Fin (n+d+1) → AlgPol (n+d+1) :=
    Fin.cons D (Fin.append (fun i => ∑ j, c * speed n j * rename (index d) (p i j))
      (fun j => speed n j * D))
  have ht : Tendsto (arc d s) (𝓝 0) (𝓝 0) := by
    simpa only [arc_zero] using (analytic_arc d s 0).continuousAt.tendsto
  have hD (z : ℂ) : value (extended g s z) D = value (g (arc d s z)) q := value_index ..
  refine ⟨F,D,analytic_extended ha s,by rw [hD,arc_zero]; exact hp.self_of_nhds.1,?_⟩
  filter_upwards [ht.eventually ha.eventually_analyticAt,ht.eventually hp] with z hz h
  have hn : value (extended g s z) D ≠ 0 := (hD z).symm ▸ h.1
  have hc : value (extended g s z) c = (s : ℂ) := by simp [value,c]
  refine Fin.cases ?_ fun k => Fin.addCases (fun i => ?_) (fun j => ?_) k
  · change deriv (fun t : ℂ => t) z = value (extended g s z) D / value (extended g s z) D
    rw [deriv_id'',div_self hn]
  · have hf : F (index d i) = ∑ j, c * speed n j * rename (index d) (p i j) := by simp [F,index]
    change deriv (fun t => extended g s t (index d i)) z = value (extended g s z) (F (index d i)) / _
    have hi (t : ℂ) : extended g s t (index d i) = g (arc d s t) i := congrFun (extended_index ..) i
    simp only [hi,deriv_chart g s z hz i,hf,map_sum,map_mul,hc,value_speed,value_index,hD,Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by rw [h.2 i j,mul_div_assoc]
  · have hf : F (Fin.natAdd n j).succ = speed n j * D := by simp [F]
    have hj (t : ℂ) : extended g s t (Fin.natAdd n j).succ = path d t j := by simp [extended]
    simp only [hj,hf,map_mul,value_speed,mul_div_cancel_right₀ _ hn]
    exact (hasDerivAt_pi.mp (path_deriv d z) j).deriv

end ZilberPink.Separation.Curve
