import ZilberPink.DirichletDistanceSupport
import ZilberPink.DirichletDistanceGradient
import ZilberPink.DirichletDistanceNorm
import ZilberPink.DirichletDistanceUnique

/-!
# A priori estimates on a compact planar region with regular boundary
-/

namespace ZilberPink.Energy.Dirichlet

open Matrix Set Filter Metric Hermitian TraceDistance
open scoped Topology ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {S : Set ℂ}

theorem RegularBoundary.exterior (h : RegularBoundary S) (hc : IsCompact S) :
    ∃ a R : ℝ, 0 < a ∧ ExteriorDisks S a R := by
  classical
  let U (a : ℝ) := {y : ℂ | y ∈ frontier S → ∃ p, a ≤ radiusSq p y ∧ dist y p ≤ 1 ∧
    ∀ w ∈ S, radiusSq p y ≤ radiusSq p w}
  have hh (y : ℂ) (hy : y ∈ frontier S) : ∃ a : ℝ, 0 < a ∧ U a ∈ 𝓝 y :=
    h.local_support hc.isClosed hy
  choose a ha hU using hh
  have hf : IsCompact (frontier S) := hc.of_isClosed_subset isClosed_frontier hc.isClosed.frontier_subset
  obtain ⟨t,ht⟩ := hf.elim_nhds_subcover' (fun y hy => U (a y hy)) hU
  let f : frontier S → ℝ := fun z => a z z.property
  have hp : ∃ c : ℝ, 0 < c ∧ ∀ y ∈ t, c ≤ f y := by
    rcases t.eq_empty_or_nonempty with he | he
    · exact ⟨1,zero_lt_one,by simp [he]⟩
    obtain ⟨x,_,hx⟩ := t.exists_min_image f he
    exact ⟨f x,ha _ _,hx⟩
  obtain ⟨c,hc',hhc⟩ := hp
  obtain ⟨D,hD⟩ := hc.bddAbove_image continuous_norm.continuousOn
  refine ⟨c,(2*D+1)^2,hc',fun y hy => ?_⟩
  obtain ⟨z,hz,hu⟩ := mem_iUnion₂.mp (ht hy)
  obtain ⟨p,hp,hd,he⟩ := hu hy
  refine ⟨p,(hhc z hz).trans hp,fun w hw => ⟨he w hw,?_⟩⟩
  rw [radiusSq_eq]
  apply pow_le_pow_left₀ dist_nonneg
  have h₁ := dist_triangle w y p
  have h₂ : dist w y ≤ ‖w‖ + ‖y‖ := by rw [dist_eq_norm]; exact norm_sub_le _ _
  linarith only [h₁,h₂,hd,hD (mem_image_of_mem _ hw),hD (mem_image_of_mem _ (hc.isClosed.frontier_subset hy))]

theorem RegularBoundary.uniform_bounds (h : RegularBoundary S) (hc : IsCompact S) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
      {X : FlatCover F Ω} {ρ : F →* Mat r} (H : HarmonicMetric X ρ S) (_ : S ⊆ X.base)
      (_ : 0 < r) (V : Ω → Mat r) (b d : ℝ), 0 ≤ b →
      (∀ g p, V (X.deck g p) = (ρ g)ᴴ * V p * ρ g) →
      (∀ (L : Sheet X) z, z ∈ S → z ∈ L.region → MetricGerm (V ∘ L.lift) z) →
      (∀ p, X.z p ∈ frontier S → H.value p = V p) →
      (∀ (L : Sheet X) z, z ∈ interior S → z ∈ L.region →
        pair (V (L.lift z)) (V (L.lift z)) (tension (V ∘ L.lift) z) (tension (V ∘ L.lift) z) ≤ b^2) →
      (∀ (L : Sheet X) z, z ∈ frontier S → z ∈ L.region → Hermitian.density (V ∘ L.lift) z ≤ d) →
      (∀ p, X.z p ∈ S → delta (H.value p) (V p) ≤ C*b) ∧
        (∀ (L : Sheet X) z, z ∈ S → z ∈ L.region → Hermitian.density (H.value ∘ L.lift) z ≤ 2*d + C*r*b^2) := by
  obtain ⟨a,R,ha,he⟩ := h.exterior hc
  let C := max (R^2/(4*a)) (R^4/(2*a^3))
  refine ⟨C,(by positivity : 0 ≤ R^2/(4*a)).trans (le_max_left _ _),?_⟩
  intro F Ω inst inst' r X ρ H hs hr V b d hb hv hm hf ht hd
  constructor
  · intro p hp
    letI : Nonempty Ω := ⟨p⟩
    obtain ⟨z,hz,_⟩ := hc.exists_mem_frontier_infDist_compl_eq_dist hp
    obtain ⟨x,hx,hy⟩ := he z hz
    have hh (w : ℂ) (hw : w ∈ S) : a ≤ radiusSq x w ∧ radiusSq x w ≤ R :=
      ⟨hx.trans (hy w hw).1,(hy w hw).2⟩
    calc
      _ ≤ barrier x a R b (X.z p) := H.disk_bound hc hs hr hv hm hf hb ht ha hh p hp
      _ ≤ b*R^2/4/a := (barrier_values ha hb (hh _ hp).1 (hh _ hp).2).2.1
      _ = R^2/(4*a)*b := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hb
  intro L z hz hl
  letI : Nonempty Ω := ⟨L.lift z⟩
  calc
    _ ≤ 2*d + 2*r*(b^2 * R^4 / (4*a^3)) :=
      H.reference_gradient hc hs hr hv hm hf hb ht ha he (fun _ hy => h.dense hy) hd L z hz hl
    _ = 2*d + (R^4/(2*a^3))*r*b^2 := by ring
    _ ≤ _ := by gcongr; exact le_max_right _ _

end
end ZilberPink.Energy.Dirichlet
