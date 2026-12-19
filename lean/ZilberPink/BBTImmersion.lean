import ZilberPink.BBTFactor

/-!
# Restriction of a closed period immersion to an algebraic subvariety
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open DomainQuotient ComplexGerms
namespace AlgebraicPeriodFactor

variable {hs : M.Smooth} {hΓ : V.monodromyGroup z ≤ Γ}
  (F : V.AlgebraicPeriodFactor hs hΓ N)

theorem regular_image (Z : Subvariety T) {t : T} (ht : t ∈ (Z : Set T)) (l : ℕ) :
    Regular (F.embed '' (N.value ⁻¹' (Z : Set T))) (F.embed (N.point t)) l ↔
      Nonempty (N.ImmersedPlot Z t (Order.height Z).toNat) ∧ l = (Order.height Z).toNat := by
  obtain ⟨j,k,L,g,b,hj,hg,hb,he⟩ := F.germs t
  let S := N.value ⁻¹' (Z : Set T)
  let A := F.embed '' S
  let y := F.embed (N.point t)
  have hy : y ∈ A := ⟨N.point t,ht,rfl⟩
  have hh : BiholomorphicAt (N.affinePiece j Z) (N.chart j t) (L.coord '' (A ∩ L.region)) (L.coord y) := by
    refine ⟨g,b,hg,hb,he.self_of_nhds.1,he.self_of_nhds.2,?_,?_⟩
    · have hr := F.closed.continuous.continuousAt.eventually (L.isOpen.mem_nhds L.mem)
      obtain ⟨U,hU,hu⟩ := ((N.eventually_point_iff t _).mp (he.and hr)).in_chart hj
      filter_upwards [hU] with w hw hm
      obtain ⟨a,ha,hd,rfl⟩ := hm
      obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hu a hd hw
      change g (N.chart j a) = _ at h₁
      rw [h₁]
      exact ⟨⟨_,⟨⟨N.point a,ha,rfl⟩,h₃⟩,rfl⟩,h₂⟩
    apply eventually_nhdsWithin_iff.mp
    rw [← L.map_germ,← F.closed.isEmbedding.map_nhdsWithin_eq S (N.point t)]
    change ∀ᶠ a in 𝓝[S] (N.point t), b (L.coord (F.embed a)) ∈ N.affinePiece j Z ∧
      g (b (L.coord (F.embed a))) = L.coord (F.embed a)
    have hrep : ∀ᶠ a in 𝓝 (N.point t), N.rep (N.value a) j ≠ 0 :=
      (N.isOpen_points_chart j).mem_nhds hj
    filter_upwards [he.filter_mono nhdsWithin_le_nhds,hrep.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with a ha hd hm
    rw [ha.2]
    exact ⟨⟨N.value a,hm,hd,rfl⟩,ha.1⟩
  exact (L.regular_iff_regularLocalRing L.mem hy ht hj hh l).trans
    (and_congr_left' (N.regularLocalRing_iff_immersedPlot Z ht hj))

end AlgebraicPeriodFactor
end
end ZilberPink.Coordinates.Variation
