import ZilberPink.YHCover

/-!
# Local labels on sheets of a regular covering
-/

namespace ZilberPink.Energy.Hermitian

open Set Filter
open scoped Topology

variable {F Ω : Type*} [TopologicalSpace Ω] (X : FlatCover F Ω)

structure Sheet where
  region : Set ℂ
  open_region : IsOpen region
  lift : ℂ → Ω
  cont : ContinuousOn lift region
  proj : ∀ z ∈ region, X.z (lift z) = z

namespace Sheet

variable {X} (S : Sheet X)

def Label (a : F) (p : Ω) : Prop :=
  X.z p ∈ S.region ∧ X.deck a (S.lift (X.z p)) = p

theorem exists_label {p : Ω} (hp : X.z p ∈ S.region) : ∃ a, S.Label a p := by
  obtain ⟨a, ha⟩ := X.transitive _ p (Subtype.ext (S.proj _ hp))
  exact ⟨a, hp, ha⟩

theorem Label.nearby {S : Sheet X} {a : F} {p : Ω} (h : S.Label a p) :
    ∀ᶠ q in 𝓝 p, S.Label a q := by
  have hz : Continuous X.z := continuous_subtype_val.comp X.cover.continuous
  have hc := (S.cont _ h.1).continuousAt (S.open_region.mem_nhds h.1)
  have ht : Tendsto (fun q => X.deck a (S.lift (X.z q))) (𝓝 p) (𝓝 p) := by
    simpa only [Function.comp_apply, h.2] using
      ((X.continuous a).continuousAt.comp (hc.comp hz.continuousAt)).tendsto
  obtain ⟨V, hv, hi⟩ := isLocallyInjective_iff_nhds.mp X.cover.isLocalHomeomorph.isLocallyInjective p
  filter_upwards [hv, ht.eventually hv, hz.continuousAt.eventually (S.open_region.mem_nhds h.1)] with q hq he hh
  refine ⟨hh, hi he hq ?_⟩
  rw [X.preserves]
  exact Subtype.ext (S.proj _ hh)

def shift (a : F) : Sheet X where
  region := S.region
  open_region := S.open_region
  lift := X.deck a ∘ S.lift
  cont := (X.continuous a).comp_continuousOn S.cont
  proj z hz := by
    change (X.proj (X.deck _ _)).val = z
    rw [X.preserves]
    exact S.proj z hz

theorem agree (T : Sheet X) {V : Set ℂ} (hv : IsPreconnected V)
    (hs : V ⊆ S.region) (ht : V ⊆ T.region) {z : ℂ} (hz : z ∈ V) (he : S.lift z = T.lift z) :
    EqOn S.lift T.lift V :=
  X.cover.eqOn_of_comp_eqOn hv (S.cont.mono hs) (T.cont.mono ht)
    (fun _ hx => Subtype.ext ((S.proj _ (hs hx)).trans (T.proj _ (ht hx)).symm)) hz he

end Sheet
end ZilberPink.Energy.Hermitian
