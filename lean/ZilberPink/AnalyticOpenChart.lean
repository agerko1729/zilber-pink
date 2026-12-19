import ZilberPink.AnalyticFunctionChart

/-!
# A neighborhood homeomorphism carrying the sheaf of analytic functions
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open TopologicalSpace CategoryTheory Opposite

namespace AnalyticFunctions

variable {B : TopCat.{0}} (H : AnalyticFunctions B) {U V : Opens B} {x : B}

/-- A chart on open sets identifies the scalar function germs of the
sheaf with ordinary holomorphic functions in Euclidean space. -/
def HasCoordinates (x : B) (k : ℕ) : Prop :=
  ∃ e : OpenPartialHomeomorph B (Vec k), x ∈ e.source ∧ e x = 0 ∧
    ∀ y ∈ e.source, ∀ v : B → ℂ,
      (∃ U : Opens B, y ∈ U ∧ v ∘ Subtype.val ∈ H.sections U) ↔ AnalyticAt ℂ (v ∘ e.symm) (e y)

theorem regular_iff_coordinates (x : B) (k : ℕ) : H.Regular x k ↔ H.HasCoordinates x k := by
  constructor
  · rintro ⟨f,g,hf,hg,hfg,hgf⟩
    obtain ⟨W,hw,ho,hx⟩ := mem_nhds_iff.mp hgf
    have ht : Tendsto g (𝓝 0) (𝓝 x) := by
      have ht := (hw hx).2.2.1
      rwa [hf,ContinuousAt,hg] at ht
    obtain ⟨T,hu,ht,h₀⟩ := mem_nhds_iff.mp (hfg.and (ht.eventually (ho.mem_nhds hx)))
    let S := W ∩ f ⁻¹' T
    have hs : IsOpen S := by
      apply isOpen_iff_mem_nhds.mpr
      rintro y ⟨hy,hz⟩
      exact inter_mem (ho.mem_nhds hy) ((hw hy).2.1 (ht.mem_nhds hz))
    let e : OpenPartialHomeomorph B (Vec k) :=
      { toFun := f
        invFun := g
        source := S
        target := T
        map_source' := fun _ h => h.2
        map_target' := fun _ h => ⟨(hu h).2,show f (g _) ∈ T from (hu h).1.symm ▸ h⟩
        left_inv' := fun _ h => (hw h.1).1
        right_inv' := fun _ h => (hu h).1
        open_source := hs
        open_target := ht
        continuousOn_toFun := fun _ h => (hw h.1).2.1.continuousWithinAt
        continuousOn_invFun := fun y h => by
          have ht := (hw (hu h).2).2.2.1
          rw [(hu h).1] at ht
          exact ht.continuousWithinAt }
    exact ⟨e,⟨hx,show f x ∈ T from hf.symm ▸ h₀⟩,hf,fun _ h => (hw h.1).2.2.2⟩
  rintro ⟨e,hx,hf,he⟩
  have h₀ : 0 ∈ e.target := hf ▸ e.map_source hx
  refine ⟨e,e.symm,hf,by rw [← hf,e.left_inv hx],?_,?_⟩
  · exact (e.open_target.eventually_mem h₀).mono fun _ ht => e.right_inv ht
  filter_upwards [e.open_source.mem_nhds hx] with y hy
  exact ⟨e.left_inv hy,e.continuousAt hy,e.symm.continuousAt (e.map_source hy),he y hy⟩

end AnalyticFunctions
end
end ZilberPink.Coordinates
