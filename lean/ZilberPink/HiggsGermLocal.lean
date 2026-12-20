import ZilberPink.HiggsGermMaximum
import ZilberPink.HiggsGermConstancy
import ZilberPink.PlaneVariationAtlas
import ZilberPink.FATransport

/-!
# Sections of the graded bundle annihilated by the Higgs field

The local flat coordinates of a section lift holomorphically
to the given step. Its derivative must remain in the same
step, so the Higgs field kills its class. Representatives
need only be local.
-/

namespace ZilberPink.Coordinates.HiggsGerm

open Set Matrix Filter SplitAnalytic FixedPart FiniteMonodromy PuncturedLine AffineLine PlaneVariation
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {p : ℤ} {V : Variation (model P) r} {f : Space P → Vec r}

def Field (V : Variation (model P) r) (p : ℤ) (f : Space P → Vec r) : Prop :=
  ∀ x : Space P, ∃ v : ℂ → Vec r, AnalyticAt ℂ v (coord x) ∧ ∀ᶠ t in 𝓝 (coord x),
    v t ∈ step V.label (V.H x (line P t)) p ∧ deriv v t ∈ step V.label (V.H x (line P t)) p ∧
    hodgeComponent V.label (V.H x (line P t)) (v t) p = (V.patchMatrix x (line P t)).mulVec (f (line P t))

def size (V : Variation (model P) r) (p : ℤ) (f : Space P → Vec r) (t : ℂ) : ℝ :=
  energy V.weight p (V.Q (line P t)) (f (line P t))

theorem horizontal (V : Variation (model P) r) (x : Space P) :
    ∀ᶠ t in 𝓝 (coord x), PuncturedLine.HorizontalAt V.weight V.label (V.Q x) (V.H x ∘ line P) t := by
  have ho := V.nativeChart_open (line_curve P) x
  have hx : coord x ∈ V.nativeChart P (line P) x := ⟨coord_notMem x,by rw [line_coord]; exact V.covers x⟩
  filter_upwards [ho.eventually_mem hx] with t ht
  exact ⟨V.polarized _ _ ht.2,V.transversality x 1 _ (line_curve P t ht.1).plot
    ((tendsto_center t).eventually ((ho.eventually_mem ht).mono fun _ h => h.2))⟩

theorem Field.pure (h : Field V p f) (x : Space P) : f x ∈ piece V.label (V.H x x) p := by
  obtain ⟨v,_,he⟩ := h x
  have hh := he.self_of_nhds.2.2
  rw [line_coord,Variation.patchMatrix_self,one_mulVec] at hh
  rw [← hh]
  exact hodgeComponent_mem ..

theorem Field.represent (h : Field V p f) (x : Space P) :
    ∃ v, Section V.weight V.label (V.Q x) (V.H x ∘ line P) p v (coord x) ∧
      (∀ᶠ t in 𝓝 (coord x),
        hodgeComponent V.label (V.H x (line P t)) (v t) p = (V.patchMatrix x (line P t)).mulVec (f (line P t))) ∧
      size V p f =ᶠ[𝓝 (coord x)] value V.weight V.label (V.Q x) (V.H x ∘ line P) p v := by
  obtain ⟨v,hv,he⟩ := h x
  have hm := he.mono fun _ ht => ht.2.2
  refine ⟨v,⟨horizontal V x,hv,he.mono fun _ ht => ⟨ht.1,ht.2.1⟩⟩,hm,?_⟩
  have hn : ∀ᶠ t in 𝓝 (coord x), line P t ∈ V.patch x :=
    (line_curve P).near (coord_notMem x) (by rw [line_coord]; exact V.openPatch x x (V.covers x))
  filter_upwards [hm,hn] with t ht hn
  rw [value,Function.comp_apply,ht]
  exact (energy_transport (V.transition hn (V.covers _)) p _ (V.isometry _ _ _ hn (V.covers _))).symm

theorem Field.logMaximum (h : Field V p f) : LogMaximum P (size V p f) := by
  constructor
  · intro t ht
    obtain ⟨v,S,_,he⟩ := h.represent (of t ht)
    exact S.continuous.congr_of_eventuallyEq he
  · intro t _
    exact energy_nonneg (V.polarized _ _ (V.covers _)) (h.pure (line P t))
  intro t ht hn b hb hm
  let x := of t ht
  obtain ⟨v,S,_,he⟩ := h.represent x
  have he₀ : size V p f t = value V.weight V.label (V.Q x) (V.H x ∘ line P) p v t := he.self_of_nhds
  have hmax : IsLocalMax (fun z => Real.log (value V.weight V.label (V.Q x) (V.H x ∘ line P) p v z) + (b z).re) t := by
    filter_upwards [he,hm] with z he hm
    rwa [← he,← he₀]
  filter_upwards [S.log_maximum (he₀ ▸ hn) b hb hmax,he] with z hz h
  rwa [h,he₀]

end
end ZilberPink.Coordinates.HiggsGerm
