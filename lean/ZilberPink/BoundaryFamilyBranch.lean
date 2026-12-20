import ZilberPink.BoundaryFamilyTransport
import ZilberPink.FirstMonodromyTransfer

/-! Holomorphic continuation to a moving endpoint through a fixed
interior path and a short segment. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Matrix Filter Metric Set Infinitesimal Coordinates
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}

structure Data (E : Type) (r : ℕ) where
  D : E → Set ℂ
  A : E × ℂ → Mat r
  x : ℂ
  L : E → Mat r

namespace Data

variable (H : Data E r) (s : E)

def coeff (y : E) (z : ℂ) := H.A (y,z)

def reaches (y : E) (z : ℂ) (M : Mat r) := Reach (H.D y) (H.coeff y) H.x (H.L y) z M

structure Regular : Prop where
  openAt : ∀ z ∈ H.D s, ∀ᶠ t in 𝓝 (s,z), t.2 ∈ H.D t.1
  analytic : ∀ᶠ y in 𝓝 s, ∀ z ∈ H.D y, AnalyticAt ℂ H.A (y,z)
  mark : AnalyticAt ℂ H.L s
  det : (H.L s).det ≠ 0
  mem : H.x ∈ H.D s

variable {H s} {z : ℂ} {M : Mat r}

theorem Regular.fibers (h : H.Regular s) :
    ∀ᶠ y in 𝓝 s, AnalyticOnNhd ℂ (H.coeff y) (H.D y) ∧ (H.L y).det ≠ 0 ∧ H.x ∈ H.D y := by
  have hm : ContinuousAt (fun y : E => (y,H.x)) s := continuousAt_id.prodMk continuousAt_const
  filter_upwards [h.analytic,(continuous_id.matrix_det.continuousAt.comp h.mark.continuousAt).eventually_ne h.det,
    hm.eventually (h.openAt _ h.mem)] with y ha hd hx
  exact ⟨fun z hz => (ha z hz).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl,hd,hx⟩

theorem Regular.branch (h : H.Regular s) (hk : H.reaches s z M) :
    ∃ F : E × ℂ → Mat r, AnalyticAt ℂ F (s,z) ∧ F (s,z) = M ∧
      ∀ᶠ p in 𝓝 (s,z), H.reaches p.1 p.2 (F p) := by
  obtain ⟨hx,hz,γ,f,hf,h₀,h₁⟩ := hk
  have ha (t : I) := h.analytic.self_of_nhds _ (γ t).property
  obtain ⟨W,hW,he⟩ := exists_branches ha H.L
  have hV : AnalyticAt ℂ (W 1) s := hW.analytic ha (he.symm ▸ h.mark) 1
  have hM : W 1 s = M := by
    rw [←h₁]
    exact congrFun ((linearTable h.fibers.self_of_nhds.1).eq_of_same hW.self_of_nhds hf
      ((congrFun he s).trans h₀.symm)) 1
  let g := fun t : I => (γ t).val
  have hc : Continuous g := continuous_subtype_val.comp γ.continuous
  have hs : ∀ᶠ y in 𝓝 s, ∀ v ∈ Set.range g, v ∈ H.D y := by
    apply (isCompact_range hc).eventually_forall_of_forall_eventually
    rintro _ ⟨t,rfl⟩
    exact h.openAt _ (γ t).property
  have ht : ∀ᶠ y in 𝓝 s, H.reaches y z (W 1 y) := by
    filter_upwards [hs,hW] with y hy hW
    have hxy : H.x ∈ H.D y := hy _ ⟨0,congrArg Subtype.val γ.source⟩
    have hzy : z ∈ H.D y := hy _ ⟨1,congrArg Subtype.val γ.target⟩
    let δ : Path (⟨H.x,hxy⟩ : H.D y) (⟨z,hzy⟩ : H.D y) :=
      ⟨⟨fun t => ⟨g t,hy _ (mem_range_self t)⟩,hc.subtype_mk _⟩,
        Subtype.ext (show g 0 = H.x from congrArg Subtype.val γ.source),
        Subtype.ext (show g 1 = z from congrArg Subtype.val γ.target)⟩
    exact ⟨hxy,hzy,δ,_,hW,congrFun he y,rfl⟩
  obtain ⟨U,hU,h₀,hsol⟩ := exists_family_fundamental (h.analytic.self_of_nhds z hz)
  let F := fun p => U p * W 1 p.1
  have hF : AnalyticAt ℂ F (s,z) := hU.fun_mul (hV.comp_of_eq analyticAt_fst rfl)
  refine ⟨F,hF,by simp [F,h₀.self_of_nhds,hM],?_⟩
  obtain ⟨S,hS,T,hT,hu⟩ := mem_nhds_prod_iff.mp (hsol.and (h.openAt _ hz))
  obtain ⟨a,ha,hb⟩ := Metric.mem_nhds_iff.mp hT
  filter_upwards [(continuous_fst.tendsto (s,z)).eventually (ht.and (h₀.and (h.fibers.and hS))),
    (continuous_snd.tendsto (s,z)).eventually (ball_mem_nhds z ha)] with p hp hw
  obtain ⟨ht,h₀,⟨hA,_,_⟩,hy⟩ := hp
  have hv (v : ℂ) (hw : v ∈ ball z a) := hu (show (p.1,v) ∈ S ×ˢ T from ⟨hy,hb hw⟩)
  let x' : H.D p.1 := ⟨z,(hv _ (mem_ball_self ha)).2⟩
  let y' : H.D p.1 := ⟨p.2,(hv _ hw).2⟩
  have hd (v : ℂ) (hw : v ∈ ball z a) : ∀ᶠ w in 𝓝 v, LinearAt (H.coeff p.1) (fun t => F (p.1,t)) w := by
    filter_upwards [isOpen_ball.eventually_mem hw] with w hw
    exact ((hv _ hw).1.2.mul_const (W 1 p.1)).congr_deriv (mul_assoc _ _ _)
  obtain ⟨δ,he⟩ := (linearTable hA).on_segment (x:=x') (y:=y') (fun _ h => (hv _ h).2) hd (mem_ball_self ha) hw
  change (linearTable hA).transport.move δ (U (p.1,z) * W 1 p.1) = F p at he
  rw [h₀,one_mul] at he
  exact Reach.trans hA ht (he ▸ reach_move hA δ (W 1 p.1))

end Data
end
end ZilberPink.Fuchsian.BoundaryFamily
