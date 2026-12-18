import Mathlib.Analysis.Normed.Module.Connected
import ZilberPink.AnalyticSectionCharts
import ZilberPink.AnalyticZeroCharts

/-!
# Analytic sections on countably many compact subsets of an image

For a holomorphic map of open sets in complex coordinate space, cover
its image by compact sets carrying right inverses. Each inverse extends
holomorphically near each point of its compact set. The right inverse
equation is required only on that set, even when the image is singular.
-/

namespace ZilberPink.Coordinates

open Filter Set Metric
open scoped Topology

variable {d n k : ℕ} {U : Set (Vec d)} {F : Vec d → Vec n} {S T : Set (Vec n)}

/-- A section on a compact part of an image, holomorphic as a germ
in the ambient space at each point of the compact set. -/
def SectionCover (F : Vec d → Vec n) (U : Set (Vec d)) (S : Set (Vec n)) : Prop :=
  ∃ C : Set ((Vec n → Vec d) × Set (Vec n)), C.Countable ∧
    (∀ c ∈ C, IsCompact c.2 ∧ AnalyticOnNhd ℂ c.1 c.2 ∧ MapsTo c.1 c.2 U ∧
      ∀ y ∈ c.2, F (c.1 y) = y) ∧ S ⊆ ⋃ c ∈ C, c.2

namespace SectionCover

theorem mono (h : SectionCover F U S) (ht : T ⊆ S) : SectionCover F U T := by
  obtain ⟨C, hc, hs, hu⟩ := h
  exact ⟨C, hc, hs, ht.trans hu⟩

theorem union (h : SectionCover F U S) (h' : SectionCover F U T) :
    SectionCover F U (S ∪ T) := by
  obtain ⟨C, hc, hs, hu⟩ := h
  obtain ⟨D, hd, ht, hv⟩ := h'
  refine ⟨C ∪ D, hc.union hd, fun a ha => ha.elim (hs a) (ht a), ?_⟩
  rintro z (hz | hz)
  · obtain ⟨c, he, hf⟩ := mem_iUnion₂.mp (hu hz)
    exact mem_iUnion₂.mpr ⟨c, Or.inl he, hf⟩
  · obtain ⟨c, he, hf⟩ := mem_iUnion₂.mp (hv hz)
    exact mem_iUnion₂.mpr ⟨c, Or.inr he, hf⟩

theorem iUnion {ι : Type*} [Countable ι] {A : ι → Set (Vec n)}
    (h : ∀ i, SectionCover F U (A i)) : SectionCover F U (⋃ i, A i) := by
  choose C hc hs hu using h
  refine ⟨⋃ i, C i, countable_iUnion hc, ?_, ?_⟩
  · intro c hm
    obtain ⟨i, hi⟩ := mem_iUnion.mp hm
    exact hs i c hi
  · intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hy
    obtain ⟨c, hci, he⟩ := mem_iUnion₂.mp (hu i hi)
    exact mem_iUnion₂.mpr ⟨c, mem_iUnion.mpr ⟨i, hci⟩, he⟩

theorem compose {q : Vec k → Vec d} {W : Set (Vec k)}
    (h : SectionCover (F ∘ q) W S) (hq : AnalyticOnNhd ℂ q W) (hw : MapsTo q W U) :
    SectionCover F U S := by
  obtain ⟨C, hc, hs, hu⟩ := h
  let f (c : (Vec n → Vec k) × Set (Vec n)) := (q ∘ c.1, c.2)
  refine ⟨f '' C, hc.image _, ?_, ?_⟩
  · rintro _ ⟨c, hm, rfl⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hs c hm
    exact ⟨h₁, fun y hy => (hq _ (h₃ hy)).comp (h₂ y hy), hw.comp h₃, h₄⟩
  · intro y hy
    obtain ⟨c, hci, he⟩ := mem_iUnion₂.mp (hu hy)
    exact mem_iUnion₂.mpr ⟨f c, ⟨c, hci, rfl⟩, he⟩

private theorem of_balls (ho : IsOpen U)
    (h : ∀ (x : Vec d) (ε : ℝ), 0 < ε → ball x ε ⊆ U →
      SectionCover F (ball x ε) (F '' ball x ε)) : SectionCover F U (F '' U) := by
  choose ε hp he using fun x (hx : x ∈ U) => Metric.isOpen_iff.mp ho x hx
  obtain ⟨C, hc, hC⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_nhds_subcover'
    (fun x hx => ball x (ε x hx)) fun x hx => ball_mem_nhds _ (hp x hx)
  letI := hc.to_subtype
  let W (i : C) := ball i.val.val (ε i.val.val i.val.property)
  have hW (i : C) : SectionCover F U (F '' W i) := by
    have e := h i.val.val _ (hp _ i.val.property) (he _ i.val.property)
    exact compose (F := F) (q := id) e analyticOnNhd_id (he _ i.val.property)
  apply (iUnion hW).mono
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, hi, hv⟩ := mem_iUnion₂.mp (hC hx)
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, x, hv, rfl⟩

end SectionCover

theorem analytic_sectionCover {d n : ℕ} {F : Vec d → Vec n} {U : Set (Vec d)}
    (ho : IsOpen U) (ha : AnalyticOnNhd ℂ F U) : SectionCover F U (F '' U) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    refine SectionCover.of_balls ho fun x ε hp he => ?_
    let W := ball x ε
    have hf : AnalyticOnNhd ℂ F W := fun y hy => ha y (he hy)
    obtain ⟨h, C, hh, hn, hc, hC, heq⟩ := exists_regular_sections isOpen_ball ⟨x, mem_ball_self hp⟩ hf
    have hreg : SectionCover F W (F '' {y ∈ W | h y ≠ 0}) := ⟨C, hc, hC, heq⟩
    by_cases hd : d = 0
    · subst d
      obtain ⟨z, _, hz⟩ := hn
      apply hreg.mono
      rintro _ ⟨y, hy, rfl⟩
      exact ⟨y, ⟨hy, (Subsingleton.elim z y) ▸ hz⟩, rfl⟩
    obtain ⟨T, ht, hT, hcov⟩ :=
      exists_zero_charts isOpen_ball (isConnected_ball hp).isPreconnected hh hn
    letI := ht.to_subtype
    let L (i : T) := (F ∘ i.val.1) '' i.val.2
    have hL (i : T) : SectionCover F W (L i) := by
      obtain ⟨h₁, h₂, h₃⟩ := hT i i.property
      have h₄ : AnalyticOnNhd ℂ (F ∘ i.val.1) i.val.2 := fun u hu => (hf _ (h₃ hu)).comp (h₂ _ hu)
      exact (ih (d - 1) (by omega) h₁ h₄).compose h₂ h₃
    apply (hreg.union (SectionCover.iUnion hL)).mono
    rintro _ ⟨y, hy, rfl⟩
    by_cases hy' : h y = 0
    · obtain ⟨i, hi, z, hz, rfl⟩ := mem_iUnion₂.mp (hcov ⟨hy, hy'⟩)
      exact Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, z, hz, rfl⟩)
    · exact Or.inl ⟨y, ⟨hy, hy'⟩, rfl⟩

end ZilberPink.Coordinates
