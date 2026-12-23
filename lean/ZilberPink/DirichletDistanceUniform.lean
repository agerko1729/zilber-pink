import ZilberPink.DirichletDistanceSupport
import ZilberPink.DirichletDistanceBoundary
import ZilberPink.DirichletDistanceBound
import ZilberPink.DirichletDistanceDisk
import ZilberPink.DirichletDistanceNorm
import ZilberPink.DirichletDistanceUnique

/-!
# A priori estimates on a compact planar region with regular boundary
-/

/-!
## A gradient estimate in terms of a smooth reference field

The geometry is given by exterior tangent disks of uniformly
positive radius and a dense set of directions approaching
each boundary point through the region.
-/

namespace ZilberPink.Energy.Dirichlet

open Matrix Filter Set Hermitian TraceDistance
open scoped ComplexOrder Matrix.Norms.Frobenius Topology
noncomputable section

def ExteriorDisks (S : Set ℂ) (a R : ℝ) : Prop :=
  ∀ z ∈ frontier S, ∃ p : ℂ, a ≤ radiusSq p z ∧ ∀ y ∈ S, radiusSq p z ≤ radiusSq p y ∧ radiusSq p y ≤ R

namespace HarmonicMetric

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {S : Set ℂ} (H : HarmonicMetric X ρ S)
    (hc : IsCompact S) (hs : S ⊆ X.base) (hr : 0 < r) {V : Ω → Mat r}
    (hv : ∀ g p, V (X.deck g p) = (ρ g)ᴴ * V p * ρ g)
    (hm : ∀ (L : Sheet X) z, z ∈ S → z ∈ L.region → MetricGerm (V ∘ L.lift) z)
    (hf : ∀ p, X.z p ∈ frontier S → H.value p = V p)
    {b : ℝ} (hb : 0 ≤ b)
    (ht : ∀ (L : Sheet X) z, z ∈ interior S → z ∈ L.region →
      pair (V (L.lift z)) (V (L.lift z)) (tension (V ∘ L.lift) z) (tension (V ∘ L.lift) z) ≤ b^2)

include hc hs hr hv hm hf hb ht in
theorem disk_bound [Nonempty Ω] {p : ℂ} {a R : ℝ} (ha : 0 < a)
    (he : ∀ y ∈ S, a ≤ radiusSq p y ∧ radiusSq p y ≤ R) :
    ∀ x, X.z x ∈ S → delta (H.value x) (V x) ≤ barrier p a R b (X.z x) := by
  have hl (y : ℂ) (hy : y ∈ S) := barrier_values ha hb (he y hy).1 (he y hy).2
  have hu (y : ℂ) (hy : y ∈ S) := smooth_barrier (ha.trans_le (he y hy).1) a R b
  apply H.distance_bound hc hs hr hv hm (fun y hy => (hu y hy).at.continuousAt.continuousWithinAt)
    (fun y hy => (hl y hy).1)
  · intro x hx
    have hy := hc.isClosed.frontier_subset hx
    have h : (H.value x).PosDef := H.trial.pos x hy
    rw [← hf x hx,(delta_eq hr h h).mpr rfl]
    exact (hl _ hy).1
  exact fun L y hy hz => ⟨hu y (interior_subset hy),b,hb,(hl y (interior_subset hy)).2.2,ht L y hy hz⟩

include hc hs hr hv hm hf hb ht in
theorem reference_gradient [Nonempty Ω] {a R d : ℝ} (ha : 0 < a) (he : ExteriorDisks S a R)
    (hu : ∀ z ∈ frontier S, Dense {v | approaches S z v})
    (hd : ∀ (L : Sheet X) z, z ∈ frontier S → z ∈ L.region → Hermitian.density (V ∘ L.lift) z ≤ d) :
    ∀ (L : Sheet X) z, z ∈ S → z ∈ L.region →
      Hermitian.density (H.value ∘ L.lift) z ≤ 2*d + 2*r*(b^2 * R^4 / (4 * a^3)) := by
  apply H.gradient_bound hc hs
  intro L z hz hl
  obtain ⟨p,h₁,h₂⟩ := he z hz
  have hp := ha.trans_le h₁
  let B := barrier p (radiusSq p z) R b
  have hb' := H.disk_bound hc hs hr hv hm hf hb ht hp h₂
  have hK : ∀ᶠ y in 𝓝 z, y ∈ S → delta ((H.value ∘ L.lift) y) ((V ∘ L.lift) y) ≤ B y := by
    filter_upwards [L.open_region.eventually_mem hl] with y hy hy'
    have hyz := L.proj _ hy
    have k := hb' (L.lift y) (hyz.symm ▸ hy')
    rwa [hyz] at k
  have hS := hc.isClosed.frontier_subset hz
  have hE := hf _ ((L.proj z hl).symm ▸ hz)
  have hZ : B z = 0 := by simp [B,barrier]
  have h := density_contact hr (H.metric L z hS hl) (hm L z hS hl) hE
    (smooth_barrier hp (radiusSq p z) R b) hZ hK (hu z hz)
  rw [speed_barrier hp] at h
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_left (hd L z hz hl) (by norm_num)) ?_)
  gcongr

end HarmonicMetric
end
end ZilberPink.Energy.Dirichlet

/-! ## Estimates on the whole region -/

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
