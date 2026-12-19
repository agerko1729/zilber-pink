import ZilberPink.ResolutionVertical
import ZilberPink.WeierstrassCoordinates

/-!
# Local monomialization along arbitrary approaching ultrafilters

The source dimension is unchanged. The statement concerns analytic
germs and does not construct a global modification.
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section

theorem resolves (n : ℕ) : Resolves n := by
  induction n with
  | zero =>
    intro F hF f hf hn
    obtain ⟨x,hx⟩ := hn.exists
    rw [Subsingleton.elim x 0] at hx
    exact ⟨⟨id,analyticAt_id,rfl,by rwa [map_id]⟩,Normal.unit hf hx⟩
  | succ d ih =>
    intro F hF f hf hn
    obtain ⟨r,hr,ha⟩ := Metric.mem_nhds_iff.mp hf.eventually_analyticAt
    obtain ⟨y,hy,hy'⟩ := (hn.and_eventually (Metric.ball_mem_nhds _ hr)).exists
    obtain ⟨e,he⟩ := Weierstrass.exists_finite_order_coordinates (f := f)
      Metric.isOpen_ball (convex_ball _ _).isPreconnected ha ⟨y,hy',hy⟩
    have ht : analyticOrderAt (fun t => f (e (0,t+0))) 0 < ⊤ := by
      simpa only [zero_add,add_zero] using he 0 (Metric.mem_ball_self hr)
    obtain ⟨m,hm⟩ := ENat.ne_top_iff_exists.mp ht.ne
    let G := F.map e.symm
    have hG : (G : Filter (Pair d)) ≤ 𝓝 (0,0) := by
      have h := (e.symm.continuous.tendsto 0).mono_left hF
      rwa [map_zero] at h
    have he' : (F : Filter (Vec (d+1))) ≤ map e (G : Filter (Pair d)) :=
      le_map_of_section le_rfl (Eventually.of_forall e.apply_symm_apply)
    have hz : e (0,0) = 0 := e.map_zero
    have hg := e.toContinuousLinearMap.analyticAt (0,0)
    apply Solved.comp hg hz he'
    have ho : analyticOrderAt (fun t => f (e (0,t+0))) 0 < (m+1 : ℕ) := by
      rw [← hm]
      exact_mod_cast Nat.lt_succ_self m
    have hh := ih.vertical (m+1) 0 G hG (f ∘ e) (hf.comp_of_eq hg hz) ho
      (fun _ => 1) analyticAt_const (by simp)
    simpa only [one_mul] using hh

theorem exists_chart {n : ℕ} {x : Vec n} {F : Ultrafilter (Vec n)} (hF : (F : Filter (Vec n)) ≤ 𝓝 x)
    {ι : Type} [Finite ι] (a : ι → Vec n → ℂ) (ha : ∀ i, AnalyticAt ℂ (a i) x) :
    ∃ C : Chart n F x, ∀ i, Simple (a i ∘ C.g) := by
  let f := fun y : Vec n => x+y
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.fun_add analyticAt_id
  have h₀ : f 0 = x := add_zero x
  let G := F.map (fun y => y-x)
  have hG : (G : Filter (Vec n)) ≤ 𝓝 0 := by
    have h := ((show Continuous (fun y : Vec n => y-x) from continuous_id.sub continuous_const).tendsto x).mono_left hF
    rwa [sub_self] at h
  have he : (F : Filter (Vec n)) ≤ map f (G : Filter (Vec n)) :=
    le_map_of_section le_rfl (Eventually.of_forall fun y => add_sub_cancel x y)
  obtain ⟨C,hC,_⟩ := (resolves n).many hG (fun i => a i ∘ f) (fun i => (ha i).comp_of_eq hf h₀)
  exact ⟨C.comp f hf h₀ he,hC⟩

end
end ZilberPink.ComplexGerms.Resolution
