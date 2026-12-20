import ZilberPink.ArithmeticProjectionSnoc
import ZilberPink.TupleOrbitClosure
import ZilberPink.GaugeGenericTuple
import ZilberPink.GenericGraphPoint

/-!
# Lifting nearby arithmetic conjugates by one coordinate

A free coordinate can be chosen generic in any neighborhood.
On an analytic graph, the lift of a nearby conjugate has exactly
the relations of the original tuple. This follows by lifting
specializations again at the new center and using local uniqueness
of the graph and density of conjugates.
-/

namespace ZilberPink.Specialization

open Set Filter Function Coordinates
open scoped Topology
noncomputable section

variable {n : ℕ} {z : ℂ} {x y : Vec n}

private theorem forward (σ : ArithmeticAut) (x : Vec n) : Specializes x (σ ∘ x) := by
  intro q hq
  exact (GaugeDescent.value_act x q σ).trans ((congrArg σ hq).trans (map_zero σ))

private theorem backward (σ : ArithmeticAut) (x : Vec n) : Specializes (σ ∘ x) x := by
  have h := forward σ.symm (σ ∘ x)
  rwa [show σ.symm ∘ (σ ∘ x) = x from funext fun i => σ.symm_apply_apply _] at h

private theorem act_cons (σ : ArithmeticAut) (z : ℂ) (x : Vec n) :
    σ ∘ Fin.cons z x = Fin.cons (σ z) (σ ∘ x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp

private theorem generic_cons (y : Vec n) (z : ℂ) {A : Set ℂ} (hA : A ∈ 𝓝 z) :
    ∃ w ∈ A, ∀ v : ℂ, Specializes (Fin.cons w y) (Fin.cons v y) := by
  let g : Vec 1 → Vec (n+1) := fun t => Fin.cons (t 0) y
  have ha : AnalyticOnNhd ℂ g univ := by
    intro t _
    apply analyticAt_pi_iff.mpr
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact analyticAt_pi_iff.mp (analyticAt_id (𝕜:=ℂ) (z:=t)) 0
    · simpa only [g,Fin.cons_succ] using (analyticAt_const (𝕜:=ℂ) (v:=y j) (x:=t))
  let u : (univ : Set (Vec 1)) := ⟨fun _ => z,mem_univ _⟩
  have hc : Continuous (fun t : (univ : Set (Vec 1)) => t.val 0) :=
    (continuous_apply _).comp continuous_subtype_val
  have hd := dense_specializes isOpen_univ isPreconnected_univ ha ha
  obtain ⟨t,ht,hh⟩ := mem_closure_iff_nhds.mp (hd u) _ (hc.tendsto u hA)
  exact ⟨t.val 0,ht,fun v => (hh (fun _ => v) (mem_univ _)).1⟩

private theorem reverse_graph {w : ℂ} {f : Vec n → ℂ}
    (he : Specializes (Fin.cons z x) (Fin.cons w y)) (hy : Specializes y x)
    (hg : ∀ᶠ t : ℂ × Vec n in 𝓝 (w,y),
      Specializes (Fin.cons z x) (Fin.cons t.1 t.2) → t.1 = f t.2) :
    Specializes (Fin.cons w y) (Fin.cons z x) := by
  obtain ⟨g,hg',h₀,hl⟩ := LowerDimension.lift_cons w y
  have ht : Tendsto (fun u => (g u,u)) (𝓝 y) (𝓝 (w,y)) := by
    rw [←h₀]
    exact hg'.continuousAt.tendsto.prodMk_nhds tendsto_id
  let b : Vec (n+1) → ℂ × Vec n := fun t => (t 0,Fin.tail t)
  have hb : Continuous b := (continuous_apply _).prodMk (continuous_pi fun j => continuous_apply j.succ)
  have hc : Tendsto b (𝓝 (Fin.cons w y)) (𝓝 (w,y)) := by
    simpa only [b,Fin.cons_zero,Fin.tail_cons] using hb.tendsto (Fin.cons w y)
  have hm := hc.eventually (hg.and ((continuous_snd.tendsto (w,y)).eventually (hl.and (ht.eventually hg))))
  obtain ⟨_,⟨hu,hv,hw⟩,σ,rfl⟩ := mem_closure_iff_nhds.mp (TupleOrbit.mem_closure he) _ hm
  simp only [act_cons,b,Fin.cons_zero,Fin.tail_cons] at hu hv hw
  have h : Specializes (Fin.cons w y) (Fin.cons (g (σ ∘ x)) (σ ∘ x)) :=
    hv (fun q hq => forward σ x q (hy q hq))
  have h' := hw (fun q hq => h q (he q hq))
  have h'' := hu ((act_cons σ z x) ▸ forward σ (Fin.cons z x))
  rw [h'.trans h''.symm,←act_cons] at h
  exact fun q hq => backward σ (Fin.cons z x) q (h q hq)

/-- Only the action on the tail is prescribed. The automorphism
can be changed to keep the extra coordinate close to its original value. -/
theorem conjugate_cons_near (x : Vec n) (z : ℂ) {A : Set ℂ} (hA : A ∈ 𝓝 z) :
    ∀ᶠ y in 𝓝 x, (∃ σ : ArithmeticAut, y = σ ∘ x) →
      ∃ σ : ArithmeticAut, y = σ ∘ x ∧ σ z ∈ A := by
  have finish (y : Vec n) (w : ℂ) (hw : w ∈ A)
      (h : Specializes (Fin.cons z x) (Fin.cons w y))
      (h' : Specializes (Fin.cons w y) (Fin.cons z x)) :
      ∃ σ : ArithmeticAut, y = σ ∘ x ∧ σ z ∈ A := by
    obtain ⟨σ,hs⟩ := exists_arithmeticAut h h'
    rw [act_cons] at hs
    have hx : σ ∘ x = y := by simpa only [Fin.tail_cons] using congrArg Fin.tail hs
    have hz : σ z = w := congrFun hs 0
    exact ⟨σ,hx.symm,hz.symm ▸ hw⟩
  rcases free_or_graph z x with hf | ⟨f,ha,h₀,hg,_⟩
  · apply Eventually.of_forall
    rintro y ⟨σ,rfl⟩
    obtain ⟨w,hw,hh⟩ := generic_cons (σ ∘ x) z hA
    apply finish _ w hw ((hf w _).mpr (forward σ x))
    have hs := hh (σ z)
    rw [←act_cons] at hs
    exact fun q hq => backward σ (Fin.cons z x) q (hs q hq)
  have ht : Tendsto (fun y => (f y,y)) (𝓝 x) (𝓝 (z,x)) := by
    rw [←h₀]
    exact ha.continuousAt.tendsto.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually (eventually_eventually_nhds.mpr hg),
    ha.continuousAt.tendsto.eventually (h₀.symm ▸ hA)] with y hh hw hy
  obtain ⟨σ,rfl⟩ := hy
  have he := hh.self_of_nhds.mpr ⟨forward σ x,rfl⟩
  exact finish _ _ hw he (reverse_graph he (backward σ x) (hh.mono fun _ h hs => (h.mp hs).2))

end
end ZilberPink.Specialization
