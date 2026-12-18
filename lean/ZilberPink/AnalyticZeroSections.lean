import Mathlib.Topology.Baire.Lemmas
import ZilberPink.AnalyticSections

/-!
# Analytic parametrizations of common zero sets

The equations can form an arbitrary family, provided all functions
are holomorphic on a common open set. On each ball where one of
them is nontrivial, pass to lower-dimensional charts and impose
all the equations again there. Induction gives a countable cover
whose images lie in the common zero set.
-/

namespace ZilberPink.Coordinates

open Filter Set Metric
open scoped Topology

variable {d n : ℕ} {U : Set (Vec d)} {F : Vec d → Vec n}

/-- An open parameter domain and a map into complex coordinate space. -/
abbrev Parametrization (d : ℕ) := Σ k : ℕ, (Vec k → Vec d) × Set (Vec k)

/-- Exact coverage by countably many holomorphic images of open sets. -/
def AnalyticParametrizations (U : Set (Vec d)) : Prop :=
  ∃ C : Set (Parametrization d), C.Countable ∧
    (∀ c ∈ C, IsOpen c.2.2 ∧ AnalyticOnNhd ℂ c.2.1 c.2.2 ∧ MapsTo c.2.1 c.2.2 U) ∧
    U ⊆ ⋃ c ∈ C, c.2.1 '' c.2.2

namespace AnalyticParametrizations

theorem of_isOpen (ho : IsOpen U) : AnalyticParametrizations U := by
  let p : Parametrization d := ⟨d, id, U⟩
  refine ⟨{p}, countable_singleton _, ?_, fun x hx => mem_iUnion₂.mpr ⟨p, mem_singleton _, x, hx, rfl⟩⟩
  rintro _ rfl
  exact ⟨ho, analyticOnNhd_id, fun _ h => h⟩

theorem iUnion {ι : Type*} [Countable ι] {S : ι → Set (Vec d)}
    (h : ∀ i, AnalyticParametrizations (S i)) : AnalyticParametrizations (⋃ i, S i) := by
  choose C hc hC he using h
  refine ⟨⋃ i, C i, countable_iUnion hc, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨ho, ha, hl⟩ := hC i p hi
    exact ⟨ho, ha, fun _ hw => mem_iUnion.mpr ⟨i, hl hw⟩⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨p, hp, hw⟩ := mem_iUnion₂.mp (he i hi)
    exact mem_iUnion₂.mpr ⟨p, mem_iUnion.mpr ⟨i, hp⟩, hw⟩

theorem image (h : AnalyticParametrizations U) (ha : AnalyticOnNhd ℂ F U) :
    AnalyticParametrizations (F '' U) := by
  obtain ⟨C, hc, hC, he⟩ := h
  let q : Parametrization d → Parametrization n := fun p => ⟨p.1, F ∘ p.2.1, p.2.2⟩
  refine ⟨q '' C, hc.image _, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨ho, hf, hl⟩ := hC p hp
    exact ⟨ho, fun _ hw => (ha _ (hl hw)).comp (hf _ hw), fun _ hw => ⟨_, hl hw, rfl⟩⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨p, hp, t, ht, rfl⟩ := mem_iUnion₂.mp (he hx)
    exact mem_iUnion₂.mpr ⟨q p, ⟨p, hp, rfl⟩, t, ht, rfl⟩

theorem sectionCover (h : AnalyticParametrizations U) (ha : AnalyticOnNhd ℂ F U) :
    SectionCover F U (F '' U) := by
  obtain ⟨C, hc, hC, he⟩ := h
  letI := hc.to_subtype
  have hh (p : C) : SectionCover F U ((F ∘ p.val.2.1) '' p.val.2.2) := by
    obtain ⟨ho, hf, hl⟩ := hC p p.property
    have hg : AnalyticOnNhd ℂ (F ∘ p.val.2.1) p.val.2.2 := fun _ hw => (ha _ (hl hw)).comp (hf _ hw)
    exact (analytic_sectionCover ho hg).compose hf hl
  apply (SectionCover.iUnion hh).mono
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨p, hp, t, ht, rfl⟩ := mem_iUnion₂.mp (he hx)
  exact mem_iUnion.mpr ⟨⟨p, hp⟩, t, ht, rfl⟩

private theorem of_balls {P : Vec d → Prop} (ho : IsOpen U)
    (h : ∀ (x : Vec d) (ε : ℝ), 0 < ε → ball x ε ⊆ U → AnalyticParametrizations {y ∈ ball x ε | P y}) :
    AnalyticParametrizations {y ∈ U | P y} := by
  choose ε hp he using fun x (hx : x ∈ U) => Metric.isOpen_iff.mp ho x hx
  obtain ⟨C, hc, hC⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_nhds_subcover'
    (fun x hx => ball x (ε x hx)) fun x hx => ball_mem_nhds _ (hp x hx)
  letI := hc.to_subtype
  let S (i : C) := {y ∈ ball i.val.val (ε i.val.val i.val.property) | P y}
  have hS (i : C) : AnalyticParametrizations (S i) := h _ _ (hp _ i.val.property) (he _ i.val.property)
  have heq : {y ∈ U | P y} = ⋃ i, S i := by
    ext y
    constructor
    · rintro ⟨hy, hy'⟩
      obtain ⟨i, hi, hv⟩ := mem_iUnion₂.mp (hC hy)
      exact mem_iUnion.mpr ⟨⟨i, hi⟩, hv, hy'⟩
    · intro hy
      obtain ⟨i, hi, hi'⟩ := mem_iUnion.mp hy
      exact ⟨he _ i.val.property hi, hi'⟩
  rw [heq]
  exact iUnion hS

end AnalyticParametrizations

/-- All the equations hold throughout each parameter domain. -/
theorem analytic_zero_parametrizations {ι : Type*} {G : ι → Vec d → ℂ}
    (ho : IsOpen U) (hG : ∀ i, AnalyticOnNhd ℂ (G i) U) :
    AnalyticParametrizations {x ∈ U | ∀ i, G i x = 0} := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    refine AnalyticParametrizations.of_balls ho fun x ε hp he => ?_
    let W := ball x ε
    let S := {y ∈ W | ∀ i, G i y = 0}
    change AnalyticParametrizations S
    by_cases hh : ∀ i y, y ∈ W → G i y = 0
    · have hS : S = W := Subset.antisymm (fun _ hy => hy.1) (fun y hy => ⟨hy, fun i => hh i y hy⟩)
      rw [hS]
      exact AnalyticParametrizations.of_isOpen isOpen_ball
    push Not at hh
    obtain ⟨i, y, hy, hn⟩ := hh
    by_cases hd : d = 0
    · subst d
      have hS : S = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz => hn ((Subsingleton.elim z y) ▸ hz.2 i)
      rw [hS]
      exact AnalyticParametrizations.of_isOpen isOpen_empty
    obtain ⟨C, hc, hC, hcov⟩ := exists_zero_charts isOpen_ball (isConnected_ball hp).isPreconnected
      (fun z hz => hG i z (he hz)) ⟨y, hy, hn⟩
    letI := hc.to_subtype
    let T (p : C) := {w ∈ p.val.2 | ∀ j, G j (p.val.1 w) = 0}
    have hT (p : C) : AnalyticParametrizations (p.val.1 '' T p) := by
      obtain ⟨hw, hq, hl⟩ := hC p p.property
      have hg (j : ι) : AnalyticOnNhd ℂ (G j ∘ p.val.1) p.val.2 :=
        fun _ ht => (hG j _ (he (hl ht))).comp (hq _ ht)
      exact (ih (d - 1) (by omega) hw hg).image (fun t ht => hq t ht.1)
    have hS : S = ⋃ p : C, p.val.1 '' T p := by
      ext z
      constructor
      · rintro ⟨hz, hz'⟩
        obtain ⟨p, hpc, w, hw, rfl⟩ := mem_iUnion₂.mp (hcov ⟨hz, hz' i⟩)
        exact mem_iUnion.mpr ⟨⟨p, hpc⟩, w, ⟨hw, hz'⟩, rfl⟩
      · intro hz
        obtain ⟨p, w, ⟨hw, hw'⟩, rfl⟩ := mem_iUnion.mp hz
        exact ⟨(hC p p.property).2.2 hw, hw'⟩
    rw [hS]
    exact AnalyticParametrizations.iUnion hT

theorem analytic_zero_sectionCover {ι : Type*} {G : ι → Vec d → ℂ}
    (ho : IsOpen U) (hF : AnalyticOnNhd ℂ F U) (hG : ∀ i, AnalyticOnNhd ℂ (G i) U) :
    SectionCover F {x ∈ U | ∀ i, G i x = 0} (F '' {x ∈ U | ∀ i, G i x = 0}) :=
  (analytic_zero_parametrizations ho hG).sectionCover (fun x hx => hF x hx.1)

/-- A nonmeagre image with a countable compact section cover has
a local analytic section defined on an ambient neighborhood. -/
theorem SectionCover.exists_section_of_nonmeagre {S : Set (Vec n)} (h : SectionCover F U S)
    (hn : ¬ IsMeagre S) :
    ∃ (y : Vec n) (g : Vec n → Vec d), AnalyticAt ℂ g y ∧ ∀ᶠ v in 𝓝 y, g v ∈ U ∧ F (g v) = v := by
  obtain ⟨C, hc, hC, hsub⟩ := h
  obtain ⟨c, hcm, hnm⟩ := exists_of_not_isMeagre_biUnion hc (fun hm => hn (hm.mono hsub))
  obtain ⟨hK, hs, hm, he⟩ := hC c hcm
  have hne : (interior c.2).Nonempty := by
    by_contra hh
    apply hnm
    apply IsNowhereDense.isMeagre
    rw [IsNowhereDense, hK.isClosed.closure_eq]
    exact not_nonempty_iff_eq_empty.mp hh
  obtain ⟨z, hz⟩ := hne
  refine ⟨z, c.1, hs z (interior_subset hz), ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hz] with v hv
  exact ⟨hm hv, he v hv⟩

end ZilberPink.Coordinates
