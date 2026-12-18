import ZilberPink.QuotientRegularDefs

/-!
# Restriction of a polarized quotient to a domain

Take the classes of the domain frames with the induced topology.
When other frames of these classes stay in the domain locally,
this is also the quotient topology from the domain. Test
holomorphicity by relative extensions in its frame coordinates.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

/-- Domain classes viewed in the ambient space of polarized flags. -/
abbrev DomainQuotient (Γ : Subgroup (RationalChange r)) (D : Set (polarizedFrames w a Q)) :=
  ↥(PolarizedQuotient.mk Γ '' D)

namespace DomainQuotient

variable {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}

def project (B : D) : DomainQuotient Γ D :=
  ⟨PolarizedQuotient.mk Γ B.val, ⟨B.val, B.property, rfl⟩⟩

theorem surjective_project : Function.Surjective (project (Γ := Γ) (D := D)) := by
  rintro ⟨_, B, hB, rfl⟩
  exact ⟨⟨B, hB⟩, rfl⟩

/-- Every other nearby representative of any domain class is itself
a domain frame. This allows globally disjoint translates. -/
def LocallySaturated (Γ : Subgroup (RationalChange r)) (D : Set (polarizedFrames w a Q)) : Prop :=
  ∀ B ∈ D, ∀ᶠ C in 𝓝 B, PolarizedQuotient.mk Γ C ∈ PolarizedQuotient.mk Γ '' D → C ∈ D

variable (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
  (hD : LocallySaturated Γ D)

include hQ hD in
theorem isOpenQuotientMap : IsOpenQuotientMap (project (Γ := Γ) (D := D)) := by
  have hm := PolarizedQuotient.isOpenQuotientMap (w := w) (a := a) Γ hQ
  refine ⟨surjective_project, (hm.continuous.comp continuous_subtype_val).subtype_mk _,
    fun S hs => isOpen_iff_mem_nhds.mpr ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hv := hs.mem_nhds hx
  rw [nhds_subtype] at hv
  obtain ⟨U, hU, hu⟩ := mem_comap.mp hv
  have hw := hm.isOpenMap.image_mem_nhds ((hD x.val x.property).and hU)
  filter_upwards [(continuous_subtype_val.tendsto (project (Γ := Γ) x)).eventually hw] with y hy
  obtain ⟨B, ⟨hl, hb⟩, he⟩ := hy
  exact ⟨⟨B, hl (he.symm ▸ y.property)⟩, hu hb, Subtype.ext he⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The holomorphic extension is only tested on frames in the
domain representing the indicated subset. -/
def Holomorphic (A : Set (DomainQuotient Γ D)) (x : DomainQuotient Γ D)
    (f : DomainQuotient Γ D → E) : Prop :=
  ∃ C : D, project C = x ∧ ∃ F : Mat r → E, AnalyticAt ℂ F C.val.val ∧
    ∀ᶠ B in 𝓝 C, project B ∈ A → F B.val.val = f (project B)

include hQ hD in
theorem holomorphic_iff {A : Set (DomainQuotient Γ D)} {x : DomainQuotient Γ D}
    (v : PolarizedQuotient w a Q Γ → E) :
    Holomorphic A x (v ∘ Subtype.val) ↔
      PolarizedQuotient.FrameHolomorphic (Subtype.val '' A) x.val v := by
  constructor
  · rintro ⟨C, rfl, F, hf, hv⟩
    refine ⟨C.val, rfl, F, hf, ?_⟩
    rw [nhds_subtype] at hv
    obtain ⟨U, hU, hu⟩ := mem_comap.mp hv
    filter_upwards [hD C.val C.property, hU] with B hb huB hA
    obtain ⟨y, hy, he⟩ := hA
    let B' : D := ⟨B, hb (he ▸ y.property)⟩
    have hy' : project B' = y := Subtype.ext he.symm
    exact hu (a := B') huB (hy'.symm ▸ hy)
  · intro h
    obtain ⟨C, rfl⟩ := surjective_project x
    obtain ⟨F, hf, hv⟩ := (PolarizedQuotient.frameHolomorphic_iff hQ C.val).mp h
    refine ⟨C, rfl, F, hf, ?_⟩
    filter_upwards [(continuous_subtype_val.tendsto C).eventually hv] with B hb hA
    exact hb ⟨project B, hA, rfl⟩

end DomainQuotient
end ZilberPink.Coordinates
