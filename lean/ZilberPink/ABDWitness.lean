import ZilberPink.AAWOrdinary

/-!
# A representative obtained from an analytic subgerm

It suffices that an analytic map into the specialization locus,
centered at a nearby identity marking, supplies the Lie tangents
of a local plot on an arithmetic subvariety of the envelope.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Specialization
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r m d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (Y : Subvariety X) (i : X) (θ : Vec m → Mat r)

/-- This pointwise property is independent of the ordinary chart. -/
def SpecializingLift (p z : Vec m) (y : X) : Prop :=
  θ z = 1 ∧ y ∈ V.patch i ∧ ∃ W ≤ Y, Chow.DefinedOverAlgebraics M.chow (W : Set X) ∧
    (∃ k, Nonempty (M.LocalPlot (W : Set X) y k)) ∧
    ∃ (l : ℕ) (c : Vec l → Vec m), AnalyticAt ℂ c 0 ∧ c 0 = z ∧
      (∀ᶠ t in 𝓝 0, Specialization.Specializes p (c t)) ∧
      ∀ T ∈ lie (V.germGroup W i y), ∃ a, derivativeAt θ z (fderiv ℂ c 0 a) = T

variable {V Y} {p : Vec m} (F : V.FrameChart p) (C : Chart p d)
    (hp : F.RegularProjection C) (he : M.arithmeticClosure {F.base 0} = (Y : Set X))

theorem FrameChart.closure_of_specializingLift
    (h : ∃ᶠ z in 𝓝 p, V.SpecializingLift Y F.i F.θ p z (F.base (F.π z))) :
    (0 : Vec d) ∈ closure {v | (F.restrict C hp he).Representative v} := by
  have hpar : Tendsto C.parameter (𝓝 p) (𝓝 0) := by
    simpa only [Chart.parameter,sub_self] using (C.analytic_parameter p).continuousAt.tendsto
  have ht : ∀ᶠ z in 𝓝 p, ∀ i j, DifferentiableAt ℂ (fun w => F.θ w i j) z :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      (F.marking i j).eventually_analyticAt.mono fun _ h => h.differentiableAt
  apply mem_closure_iff_nhds.mpr
  intro U hU
  obtain ⟨z,⟨hi,hb,W,hy,hd,⟨k,⟨P⟩⟩,l,c,hc,h₀,hs,hl⟩,hv,ha,ht,hr⟩ :=
    (h.and_eventually ((hpar.eventually hU).and ((hpar.eventually C.analytic.eventually_analyticAt).and
      (ht.and C.recover.eventually_nhds)))).exists
  have hc' : Tendsto c (𝓝 0) (𝓝 z) := h₀ ▸ hc.continuousAt.tendsto
  let f := C.parameter ∘ c
  have hf : AnalyticAt ℂ f 0 := (C.analytic_parameter _).comp hc
  have hf₀ : f 0 = C.parameter z := congrArg C.parameter h₀
  have hh : C.g ∘ f =ᶠ[𝓝 0] c := (hc'.eventually hr).and hs |>.mono fun _ hh => hh.1 hh.2
  have hz : C.g (C.parameter z) = z := by simpa only [Function.comp_apply,hf₀,h₀] using hh.eq_of_nhds
  have heq := hh.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (hf₀.symm ▸ ha.differentiableAt) hf.differentiableAt,hf₀] at heq
  let q := F.restrict C hp he
  have hbase : q.base (q.p (C.parameter z)) = F.base (F.π z) := congrArg (F.base ∘ F.π) hz
  obtain ⟨y,_,hy',hG,hg⟩ := V.germGroup_attained P hb
  refine ⟨C.parameter z,hv,(congrArg F.θ hz).trans hi,W,hy,hd,?_,V.markedGroup F.i y,V.markedGroup_rational hy',?_,?_⟩
  · rw [hbase,← P.center]
    exact P.lands.self_of_nhds
  · intro T hT
    obtain ⟨a,ha'⟩ := hl T (hG.symm ▸ (show T ∈ lie (V.markedGroup F.i y) from hT))
    refine ⟨fderiv ℂ f 0 a,?_⟩
    change derivativeAt (F.θ ∘ C.g) (C.parameter z) (fderiv ℂ f 0 a) = T
    rw [derivativeAt_comp (c := F.θ) (fun i j => hz.symm ▸ ht i j) ha.differentiableAt,hz,
      show fderiv ℂ C.g (C.parameter z) (fderiv ℂ f 0 a) = _ from DFunLike.congr_fun heq a]
    exact ha'
  rw [hbase]
  exact hg

end
end ZilberPink.Coordinates.Variation
