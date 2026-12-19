import ZilberPink.DirichletBoundaryEnergy
import ZilberPink.DirichletMinimum
import ZilberPink.YXLocalMetric

/-!
# Testing a Dirichlet minimum on a local sheet

Freeness of the deck action allows an arbitrary local
variation of a matrix representative on one sheet.
-/

namespace ZilberPink.Energy.Dirichlet.Trial

open Matrix Set Filter Hermitian Function
open scoped Topology Matrix.Norms.Frobenius ComplexOrder ContDiff
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {D : Set ℂ} (H : Trial X ρ D) (S : Sheet X)

theorem local_sheet {x : ℂ} (hx : x ∈ interior D) (hs : x ∈ S.region) :
    H.value ∘ S.lift =ᶠ[𝓝 x] H.localForm (S.lift x) := by
  have h : X.z (S.lift x) ∈ D := by rw [S.proj x hs]; exact interior_subset hx
  have ht := (S.cont x hs).continuousAt (S.open_region.mem_nhds hs)
  filter_upwards [ht.eventually (H.agrees _ h),S.open_region.mem_nhds hs,mem_interior_iff_mem_nhds.mp hx]
    with y hy hsy hdy
  rw [S.proj y hsy] at hy
  exact hy hdy

theorem density_sheet (K : FlatMetric X ρ) (hc : IsCompact D) {x : ℂ} (hx : x ∈ interior D)
    (hs : x ∈ S.region) : H.baseDensity x = Hermitian.density (H.value ∘ S.lift) x := by
  have he := S.proj x hs
  have ht := H.baseDensity_eq K hc (S.lift x) (he.symm ▸ hx)
  rw [he] at ht
  exact ht.trans (Hermitian.density_congr (H.local_sheet S hx hs)).symm

theorem value_sheet {p : Ω} (hs : X.z p ∈ S.region) (hp : X.z p ∈ D) :
    H.value p = pull (ρ (S.index p)) (H.value (S.lift (X.z p))) := by
  have h := H.equivariant (S.index p) (S.lift (X.z p)) ((S.proj _ hs).symm ▸ hp)
  rwa [(S.label_index hs).2] at h

variable {I : Set ℂ} {G : ℂ → Mat r}

structure Replacement (I : Set ℂ) (G : ℂ → Mat r) : Prop where
  closed : IsClosed I
  region : I ⊆ S.region
  inside : I ⊆ interior D
  metric : ∀ x ∈ I, MetricGerm G x
  agrees : ∀ x ∈ frontier I, G =ᶠ[𝓝 x] H.value ∘ S.lift

namespace Replacement

variable {H S} (h : H.Replacement S I G) (hd : RightDeck X)

open Classical in
def newValue (H : Trial X ρ D) (S : Sheet X) (I : Set ℂ) (G : ℂ → Mat r) (p : Ω) :=
  if X.z p ∈ I then pull (ρ (S.index p)) (G (X.z p)) else H.value p

include h in
theorem off {z : ℂ} (hz : z ∉ interior I) :
    ∀ᶠ w in 𝓝 z, ∀ p, X.z p = w → newValue H S I G p = H.value p := by
  classical
  by_cases ha : z ∈ I
  · filter_upwards [h.agrees z ⟨subset_closure ha,hz⟩] with w hw p hp
    unfold newValue
    by_cases hu : X.z p ∈ I
    · rw [if_pos hu,H.value_sheet S (h.region hu) (interior_subset (h.inside hu)),hp,hw]
      rfl
    exact if_neg hu
  filter_upwards [h.closed.isOpen_compl.mem_nhds ha] with w hw p hp
  exact if_neg (hp.symm ▸ hw)

def trial (h : H.Replacement S I G) (hd : RightDeck X) : Trial X ρ D := by
  classical
  let L := fun p => if X.z p ∈ interior I then pull (ρ (S.index p)) ∘ G else H.localForm p
  refine ⟨newValue H S I G,?_,L,?_,?_,?_⟩
  · intro p hp
    unfold newValue
    split
    · rename_i hh
      exact (h.metric _ hh).positive.self_of_nhds.conjTranspose_mul_mul_same
        (mulVec_injective_of_isUnit ((Group.isUnit (S.index p)).map ρ))
    · exact H.pos p hp
  · intro p hp
    unfold L
    split
    · rename_i hh
      have hg := (h.metric _ (interior_subset hh)).smooth.at.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
      exact (contDiffAt_const.mul hg).mul contDiffAt_const
    · exact H.smooth p hp
  · intro p hp
    have hz : Continuous X.z := continuous_subtype_val.comp X.cover.continuous
    by_cases hi : X.z p ∈ interior I
    · filter_upwards [hz.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hi),
        S.index_nearby hd (h.region (interior_subset hi))] with q hq he _
      change X.z q ∈ I at hq
      simp only [newValue,L,if_pos hq,if_pos hi,he,Function.comp_apply]
    filter_upwards [hz.continuousAt.eventually (h.off hi),H.agrees p hp] with q hq hh hv
    simpa only [L,if_neg hi] using (hq q rfl).trans (hh hv)
  · intro a p hp
    have he : X.z (X.deck a p) = X.z p := congrArg Subtype.val (X.preserves a p)
    change _ = pull (ρ a) _
    rw [newValue,newValue,he]
    by_cases hi : X.z p ∈ I
    · rw [if_pos hi,if_pos hi,S.index_deck hd (h.region hi),map_mul,pull_mul]
    rw [if_neg hi,if_neg hi]
    exact H.equivariant a p hp

end Replacement
end
end ZilberPink.Energy.Dirichlet.Trial
