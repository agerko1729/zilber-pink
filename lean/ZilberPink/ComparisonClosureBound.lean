import ZilberPink.ComparisonClosureProjection
import ZilberPink.ComparisonClosureFiber
import ZilberPink.AALGraph

/-!
# The cost of the arithmetic envelope of a regular image

Spread the graph of a fixed complex map over a coefficient
parameter. Project the arithmetic component at the joint sample
to the two factors. The fiber at the original parameter
forces the entire component to land in the arithmetic envelope.
-/

namespace ZilberPink.Coordinates.ModelObj

open Filter Set ProjectiveModel Precision
open scoped Topology
noncomputable section

variable {A B D : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics)

include ha in
private theorem graph_constraint (hd : D.M.StableOverAlgebraics) (d : D.X)
    {S : Set (D.M.Product (A.M.segre B.M))}
    (hs : ∀ v ∈ S, v.fst = d → f v.snd.fst = v.snd.snd)
    {Z : Subvariety A.X} {Y : Subvariety (D.M.Product (A.M.segre B.M))}
    (hY : Chow.DefinedOverAlgebraics (D.M.segre (A.M.segre B.M)).chow (Y : Set _))
    (hS : (Y : Set _) ⊆ S) (hx : ∃ v ∈ (Y : Set (D.M.Product (A.M.segre B.M))), v.fst = d)
    (ht : MapsTo Product.fst (Y : Set (D.M.Product (A.M.segre B.M))) (D.M.arithmeticClosure {d}))
    (hz : ∀ v ∈ (Y : Set (D.M.Product (A.M.segre B.M))), v.snd.fst ∈ (Z : Set A.X)) :
    ∀ v ∈ (Y : Set (D.M.Product (A.M.segre B.M))), v.snd.snd ∈ (hb.envelope (hf.imageClosure Z) : Set B.X) := by
  let P := A.M.segre B.M
  let hp := A.M.stableOverAlgebraics_segre B.M ha hb
  let hq := D.M.stableOverAlgebraics_segre P hd hp
  let H := (hb.envelope (hf.imageClosure Z) : Set B.X)
  let L := {v : D.M.Product P | v.snd.snd ∈ H}
  have hl : IsClosed L := (hb.envelope (hf.imageClosure Z)).isClosed.preimage
    ((A.M.regular_snd B.M).continuous.comp (D.M.regular_snd P).continuous)
  have hi (σ) : MapsTo (hq.act σ) L L := by
    intro v hv
    change (hq.act σ v).snd.snd ∈ H
    rw [D.M.act_segre P hd hp,A.M.act_segre B.M ha hb]
    exact hb.mapsTo_envelope _ σ hv
  obtain ⟨v,hv,he⟩ := hx
  apply hq.subset_of_arithmetic_fiber hd (D.M.regular_fst P).continuous
    (fun σ w => congrArg Product.fst (D.M.act_segre P hd hp σ w)) hY hl hi hv
  · rwa [he]
  intro w hw hw'
  change w.snd.snd ∈ H
  rw [← hs w (hS hw) (hw'.trans he)]
  exact hb.le_envelope _ (subset_closure (mem_image_of_mem f (hz w hw)))

include ha in
private theorem envelope_budget (hd : D.M.StableOverAlgebraics) (d : D.X)
    {S : Set (D.M.Product (A.M.segre B.M))}
    (hs : Chow.DefinedOverAlgebraics (D.M.segre (A.M.segre B.M)).chow S)
    (he : ∀ v : A.M.Product B.M, Product.mk d v ∈ S ↔ f v.fst = v.snd)
    {L : Ultrafilter ℕ} {u k : ℕ → ℕ} {Z : ℕ → Subvariety A.X} {x : ℕ → A.X} {j : Fin A.n}
    (hu : Tendsto u (L : Filter ℕ) atTop) (hk : Subpower L k u) (hz : ∀ a, Z a ∈ A.M.chartBounded (k a))
    (hx : A.M.AvoidsTests L u j Z x) (hg : ∀ a, (hf.imageClosure (Z a) : Set B.X) ⊆ B.M.arithmeticClosure {f (x a)}) :
    ∀ᶠ a in (L : Filter ℕ), hb.envelope (hf.imageClosure (Z a)) ∈ B.M.chartBounded (u a) := by
  let P := A.M.segre B.M
  let Q := D.M.segre P
  let hp := A.M.stableOverAlgebraics_segre B.M ha hb
  let hq := D.M.stableOverAlgebraics_segre P hd hp
  let y : ℕ → A.M.Product B.M := fun a => ⟨x a,f (x a)⟩
  let v : ℕ → D.M.Product P := fun a => ⟨d,y a⟩
  obtain ⟨l,hl⟩ := Segre.exists_nonzero (D.M.nonzero d)
  obtain ⟨i,hi⟩ := Ultrafilter.eventually_exists_iff.mp
    (show ∀ᶠ a in (L : Filter ℕ), ∃ i, B.M.rep (f (x a)) i ≠ 0 from
      .of_forall fun a => Segre.exists_nonzero (B.M.nonzero _))
  obtain ⟨U⟩ := A.M.exists_sampleLocus hu (hx.mem.mono fun _ hh => hh.2)
  obtain ⟨V⟩ := B.M.exists_sampleLocus (x := f ∘ x) hu hi
  have hy : ∀ᶠ a in (L : Filter ℕ), P.rep (y a) (Segre.index j i) ≠ 0 :=
    (U.valid.and hi).mono fun _ hh => (A.M.segre_nonzero_iff B.M).mpr hh
  obtain ⟨W⟩ := P.exists_sampleLocus hu hy
  have hv : ∀ᶠ a in (L : Filter ℕ), Q.rep (v a) (Segre.index l (Segre.index j i)) ≠ 0 :=
    hy.mono fun _ h => (D.M.segre_nonzero_iff P).mpr ⟨hl,h⟩
  obtain ⟨G⟩ := Q.exists_sampleLocus hu hv
  let H := {w : D.M.Product P | w.fst ∈ D.M.arithmeticClosure {d}}
  have hH : Chow.DefinedOverAlgebraics Q.chow H := by
    apply hq.defined_of_mapsTo ((D.M.arithmeticClosure_closed _).preimage (D.M.regular_fst P).continuous)
    intro σ w hw
    change (hq.act σ w).fst ∈ D.M.arithmeticClosure {d}
    rw [D.M.act_segre P hd hp]
    exact (hd.image_arithmeticClosure _ σ).subset (mem_image_of_mem _ hw)
  have hs' : ∀ w ∈ S, w.fst = d → f w.snd.fst = w.snd.snd := by
    rintro ⟨u,w⟩ hw rfl
    exact (he w).mp hw
  filter_upwards [G.member,G.budget,G.subset_fixed hu hq hs (.of_forall fun a => (he (y a)).mpr rfl),
    G.subset_fixed hu hq hH (.of_forall fun _ => D.M.subset_arithmeticClosure _ (mem_singleton d)),
    G.project_snd hd hp hu W,W.project_fst ha hb hu U,W.project_snd ha hb hu V,
    U.eq_of_avoids hu ha hk (.of_forall hz) hx,V.member,V.budget]
    with a ha' hb' hc hd' he' hl' hr hu' hv' hV
  have hX (t) (ht : t ∈ (G.Y a : Set (D.M.Product P))) : t.snd.fst ∈ (Z a : Set A.X) := by
    have hW : t.snd ∈ (W.Y a : Set _) := by rw [← he']; exact subset_closure (mem_image_of_mem _ ht)
    rw [← hu',← hl']
    exact subset_closure (mem_image_of_mem _ hW)
  let E := hb.envelope (hf.imageClosure (Z a))
  have h := graph_constraint hf ha hb hd d hs' (hq.defined_of_chartBounded hb') hc ⟨v a,ha',rfl⟩ hd' hX
  have hw : (W.Y a : Set (A.M.Product B.M)) ⊆ Product.snd ⁻¹' (E : Set B.X) := by
    rw [← he']
    exact closure_minimal (image_subset_iff.mpr h) (E.isClosed.preimage (A.M.regular_snd B.M).continuous)
  have hle : V.Y a ≤ E := by
    rw [← hr]
    exact closure_minimal (image_subset_iff.mpr hw) E.isClosed
  have ht := hb.defined_of_chartBounded hV
  have hge : E ≤ V.Y a := hb.envelope_le ht
    ((hg a).trans (B.M.arithmeticClosure_minimal ht (singleton_subset_iff.mpr hv')))
  change E ∈ B.M.chartBounded (u a)
  rwa [← le_antisymm hle hge]

include ha in
theorem envelope_image_chartBounded :
    ∃ e : ℕ, ∀ (k : ℕ) (Z : Subvariety A.X), Z ∈ A.M.chartBounded k →
      hb.envelope (hf.imageClosure Z) ∈ B.M.chartBounded ((2+k)^e) := by
  let P := A.product B
  let C : Set P.X := {v | f v.fst = v.snd}
  have hc : IsClosed C := (hf.comp (A.M.regular_fst B.M)).isClosed_equalizer (A.M.regular_snd B.M)
  obtain ⟨D,R,d,hr,_,hs⟩ := P.exists_projective_coefficient_family (A.M.stableOverAlgebraics_segre B.M ha hb) hc
  obtain ⟨e,he⟩ := uniform_avoiding_generic ha
    (fun Z x => (hf.imageClosure Z : Set B.X) ⊆ B.M.arithmeticClosure {f x})
    (fun Z _ k => hb.envelope (hf.imageClosure Z) ∈ B.M.chartBounded k) (by
      intro L u k Z x j hu hk hz hx hg
      exact envelope_budget hf ha hb D.ambient_stable d hs (Set.ext_iff.mp hr) hu hk hz hx hg)
  refine ⟨e,fun k Z hz => ?_⟩
  obtain ⟨x,hx,h₁,h₂⟩ := hf.exists_joint_arithmetic_generic Z
  exact he k Z x hz hx h₁ h₂

include ha hb in
theorem image_chartBounded :
    ∃ e : ℕ, ∀ (k : ℕ) (Z : Subvariety A.X), Z ∈ A.M.chartBounded k →
      Chow.DefinedOverAlgebraics B.M.chow (hf.imageClosure Z : Set B.X) →
      hf.imageClosure Z ∈ B.M.chartBounded ((2+k)^e) := by
  obtain ⟨e,he⟩ := envelope_image_chartBounded hf ha hb
  exact ⟨e,fun k Z hz hd => (hb.envelope_eq_iff _).mpr hd ▸ he k Z hz⟩

end
end ZilberPink.Coordinates.ModelObj
