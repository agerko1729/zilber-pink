import ZilberPink.EmbeddingChart
import ZilberPink.RegularSheetDimension

/-!
# Regularity of an individual image germ in a quotient

Test a branch in holomorphic embedding coordinates on the
quotient. The image may be regular even when the branch
parametrization is ramified.
-/

namespace ZilberPink.Coordinates.DomainQuotient

open ComplexGerms Filter Set
open scoped Topology

variable {r k l : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {A : Set (DomainQuotient Γ D)} {x : DomainQuotient Γ D}

theorem EmbeddingChart.map_germ (L : EmbeddingChart x k) :
    map L.coord (𝓝[A] x) = 𝓝[L.coord '' (A ∩ L.region)] (L.coord x) := by
  apply le_antisymm
  · refine tendsto_nhdsWithin_iff.mpr ⟨(L.continuous x L.mem).continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (L.isOpen.mem_nhds L.mem)] with y hy hm
    exact ⟨y,⟨hy,hm⟩,rfl⟩
  have ht := L.continuous_recover _ (mem_image_of_mem _ L.mem)
  rw [ContinuousWithinAt,L.left_inv _ L.mem] at ht
  intro B hB
  have hg : ∀ᶠ y in 𝓝 x, y ∈ A → L.coord y ∈ B := eventually_nhdsWithin_iff.mp hB
  have hu : Tendsto L.recover (𝓝[L.coord '' (A ∩ L.region)] (L.coord x)) (𝓝 x) :=
    ht.mono_left (nhdsWithin_mono _ (image_mono inter_subset_right))
  filter_upwards [hu.eventually hg,self_mem_nhdsWithin] with y hy hm
  obtain ⟨hr,he⟩ := L.recover_spec hm
  rw [← he]
  exact hy hr

def RegularImageGerm (x : DomainQuotient Γ D) (F : Filter (DomainQuotient Γ D)) (l : ℕ) : Prop :=
  ∃ (k : ℕ) (L : EmbeddingChart x k) (S : Set (Vec k)),
    map L.coord F = 𝓝[S] (L.coord x) ∧ RegularAt S (L.coord x) l

private theorem transfer_regular {S T : Set (Vec k)} {y : Vec k} (h : RegularAt S y l)
    (he : 𝓝[S] y = 𝓝[T] y) : RegularAt T y l := by
  have hh : ∀ᶠ u in 𝓝 y, u ∈ S ↔ u ∈ T :=
    (nhdsWithin_eq_iff_eventuallyEq.mp he).mono fun _ h => iff_of_eq h
  obtain ⟨f,g,hf,hg,h₀,h₁,h₂⟩ := h
  have ht : Tendsto f (𝓝 0) (𝓝 y) := h₀ ▸ hf.continuousAt.tendsto
  exact ⟨f,g,hf,hg,h₀,(h₁.and (ht.eventually hh)).mono fun _ h => ⟨h.2.mp h.1.1,h.1.2⟩,
    (hh.and h₂).mono fun _ h hm => h.2 (h.1.mpr hm)⟩

theorem RegularImageGerm.regular (h : RegularImageGerm x (𝓝[A] x) l) (hx : x ∈ A) :
    Regular A x l := by
  obtain ⟨k,L,S,he,hr⟩ := h
  exact (L.regular_iff L.mem hx l).mpr (transfer_regular hr (he.symm.trans L.map_germ))

theorem EmbeddingChart.regularImageGerm (L : EmbeddingChart x k) (hx : x ∈ A) (hr : Regular A x l) :
    RegularImageGerm x (𝓝[A] x) l :=
  ⟨k,L,_,L.map_germ,(L.regular_iff L.mem hx l).mp hr⟩

theorem EmbeddingChart.regular_of_isolated (L : EmbeddingChart x k) (hx : x ∈ A)
    (h : 𝓝[A] x ≤ pure x) : Regular A x 0 := by
  apply (L.regular_iff L.mem hx 0).mpr
  refine regularAt_zero ⟨x,⟨hx,L.mem⟩,rfl⟩ ?_
  apply eventually_nhdsWithin_iff.mp
  rw [← L.map_germ]
  exact h (show ∀ᶠ t in pure x, L.coord t = L.coord x from by simp)

end ZilberPink.Coordinates.DomainQuotient
