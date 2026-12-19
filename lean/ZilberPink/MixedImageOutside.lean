import ZilberPink.MixedImageLift
import ZilberPink.AnalyticDomainClosure

/-!
# A branch not locally contained in an analytic germ is densely outside it
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ImagePatch

theorem outside {T : Set (Vec n)} (P : ImagePatch n) {t : Vec P.F.d} (ht : t ∈ P.F.U)
    (hm : P.region ⊆ S) (hz : ZerosAt T (P.F.f t))
    (hf : ∃ᶠ u in 𝓝 t, P.F.f u ∉ T) :
    ∀ᶠ u in 𝓝 t, P.F.f u ∈ closure (S \ T) := by
  have ha := hz.preimage (P.F.analytic t ht) rfl
  have hn : t ∉ closure (interior (P.F.f ⁻¹' T)) :=
    fun h => (not_eventually.mpr hf) (mem_interior_iff_mem_nhds.mp (ha.mem_interior_of_closure_interior h))
  filter_upwards [P.F.isOpen.eventually_mem ht,isClosed_closure.isOpen_compl.eventually_mem hn] with u hu h
  have hw : ∃ᶠ v in 𝓝 u, P.F.f v ∉ T :=
    not_eventually.mp (fun he => h (subset_closure (mem_interior_iff_mem_nhds.mpr he)))
  refine isClosed_closure.mem_of_frequently_of_tendsto ?_ (P.F.analytic u hu).continuousAt
  exact (hw.and_eventually (P.F.isOpen.eventually_mem hu)).mono fun v hv =>
    subset_closure ⟨hm ⟨v,hv.2,rfl⟩,hv.1⟩

end ImagePatch
end
end ZilberPink.Coordinates
