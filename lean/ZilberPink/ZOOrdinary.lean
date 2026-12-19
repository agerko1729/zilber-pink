import ZilberPink.BaseDeRham
import ZilberPink.ZOData
import ZilberPink.ZOFactor
import ZilberPink.ZOLocal

/-!
# From a low graph representative to ordinary representatives

Factor the lifted low germ through the ordinary chart and
differentiate. Its arithmetic base component is parametrized
at the representative and lies in the ordinary envelope.
-/

namespace ZilberPink.Coordinates.Variation.FrameChart

open Filter Precision
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r m d : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {p : Vec m} {F : V.FrameChart p}
    (hM : M.StableOverAlgebraics) (C : Specialization.Chart p d)
    {Y : Subvariety X} (hp : F.RegularProjection C) (he : M.arithmeticClosure {F.base 0} = (Y : Set X))

include hM in
theorem NearGraph.eventually_representative (e : F.NearGraph) (N : e.System) (B : e.Base)
    (hl : e.LieBound N B) :
    ∀ᶠ a in (e.L : Filter ℕ), (F.restrict C hp he).Representative (C.parameter (e.z a)) := by
  have hy := B.inside_of_defined e.samples e.representative.scale.2 (hM.arithmeticClosure_defined _)
    e.mem_envelope
  rw [he] at hy
  have hd := (B.small e.samples e.representative.scale.2 hM).2
  have hm := B.immersedPlot e.samples e.representative.scale.2 hM
  have ht : ∀ᶠ a in (e.L : Filter ℕ), ∀ i j, DifferentiableAt ℂ (fun w => F.θ w i j) (e.z a) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      e.representative.tendsto.eventually ((F.marking i j).eventually_analyticAt.mono fun _ h => h.differentiableAt)
  have hc := (C.tendsto_parameter e.representative).eventually C.analytic.eventually_analyticAt
  filter_upwards [C.eventually_tangent e.representative N,hy,hd,hm,ht,hc,hl,e.identity,e.actual]
    with a ha hy hd hm ht hc hl hi hb
  obtain ⟨U⟩ := hm
  obtain ⟨y,_,hy',hG,hg⟩ := V.germGroup_attained U.toLocalPlot hb.2
  let q := F.restrict C hp he
  let v := C.parameter (e.z a)
  have hw : C.g v = e.z a := ha.1
  have hbase : q.base (q.p v) = e.y a := congrArg (F.base ∘ F.π) hw
  have hmark : q.Ψ v = 1 := (congrArg F.θ hw).trans hi
  change q.Representative v
  refine ⟨hmark,B.Y a,hy,hd,?_,V.markedGroup F.i y,V.markedGroup_rational hy',?_,?_⟩
  · rw [hbase,← U.center]
    exact U.lands.self_of_nhds
  · intro T hT
    obtain ⟨w,hJ,hT'⟩ := hl T (hG.symm ▸ (show T ∈ lie (V.markedGroup F.i y) from hT))
    obtain ⟨u,hu⟩ := ha.2 w hJ
    refine ⟨u,?_⟩
    change derivativeAt (F.θ ∘ C.g) v u = T
    change AnalyticAt ℂ C.g v at hc
    change fderiv ℂ C.g v u = w at hu
    rw [derivativeAt_comp (c := F.θ) (fun i j => hw.symm ▸ ht i j) hc.differentiableAt,hw,hu]
    exact hT'
  rw [hbase]
  exact hg

include hM in
theorem HasLowRepresentative.closure (h : F.HasLowRepresentative) :
    (0 : Vec d) ∈ closure {v | (F.restrict C hp he).Representative v} := by
  obtain ⟨e,N,B,hl⟩ := h
  have ht := C.tendsto_parameter e.representative
  have hv := e.eventually_representative hM C hp he N B hl
  exact mem_closure_iff_nhds.mpr fun _ hU => by
    obtain ⟨i,hi,h'⟩ := ((ht.eventually hU).and hv).exists
    exact ⟨_,hi,h'⟩

end ZilberPink.Coordinates.Variation.FrameChart
