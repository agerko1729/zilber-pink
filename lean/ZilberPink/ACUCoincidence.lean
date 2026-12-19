import ZilberPink.ACUIndividual
import ZilberPink.ACUCriterion
import ZilberPink.TorsionFreeDomain

/-!
# Coincidences as the remaining end test

When stabilizer orders are eventually locally minimal on the
escaping disks, finiteness of singular periods is equivalent
to agreement of the germs at coincident active parameters.
-/

namespace ZilberPink.Coordinates

open DomainQuotient PolarizedQuotient PeriodEnds ProjectiveModel.CurveProjection Set Filter
open scoped Topology

namespace DomainQuotient

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)} {I : Type}

def CoincidentEnds (q : I → ℂ → DomainQuotient Γ D) : Prop :=
  ∃ U ∈ 𝓝[≠] (0 : ℂ),
    ∀ i j, Escapes (q i) → Escapes (q j) → ∀ t ∈ halfDisk ∩ U, ∀ s ∈ halfDisk ∩ U,
      Varies (q i) t → Varies (q j) s → q i t = q j s → map (q i) (𝓝 t) = map (q j) (𝓝 s)

theorem CompatibleEnds.coincident {q : I → ℂ → DomainQuotient Γ D} (h : CompatibleEnds q) :
    CoincidentEnds q := by
  obtain ⟨U,hU,_,hh⟩ := h
  exact ⟨U,hU,hh⟩

end DomainQuotient

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    (V : Variation M d) (hs : M.Smooth) {x : X} {Γ : Subgroup (RationalChange d)}
    (hΓ : V.monodromyGroup x ≤ Γ) (hl : V.DomainLevel hs x Γ)

include hl in
theorem periodStabilizerCount_of_torsionFree (hfree : ∀ e ∈ Γ, IsOfFinOrder e → e = 1) (y : X) :
    V.periodStabilizerCount hΓ y = 1 := by
  obtain ⟨P⟩ := V.exists_integralPresentation hs hΓ hl
  let b := V.hodgePeriodMap hΓ hs (M.point y)
  change stabilizerCount b.val = 1
  rw [← P.acts.stabilizerCount_eq rfl rfl b]
  obtain ⟨C,hC⟩ := surjective_project (P.identification.homeo b)
  rw [← hC]
  let G := P.lattice.e.conjugateGroup Γ
  change Nat.card (flagStabilizer G C.val) = 1
  have hh (e : flagStabilizer G C.val) : e = 1 := Subtype.ext
    (P.lattice.e.torsionFree_conjugateGroup hfree _ e.property.1
      (isOfFinOrder_of_stabilizes _ P.isometry P.integral C.val e.property.1 e.property.2))
  letI : Subsingleton (flagStabilizer G C.val) := ⟨fun e f => (hh e).trans (hh f).symm⟩
  exact Nat.card_unique

variable (hp : V.data.p (whole X) ≤ 1) (E : V.PeriodEndCover hs hΓ)

include hl hp in
theorem finite_singular_iff_coincident_ends
    (hc : ∀ i, Escapes (E.q i) → ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ᶠ s in 𝓝 t,
      V.periodStabilizerCount hΓ (E.f i t) ≤ V.periodStabilizerCount hΓ (E.f i s)) :
    let S := closure (V.domainPeriodImage hΓ (V.hodgeDomain x) (whole X))
    {b ∈ S | ¬ ∃ k, Regular S b k}.Finite ↔ CoincidentEnds E.q := by
  refine (V.finite_singular_iff_compatible_ends hs hΓ hl hp E).trans ⟨CompatibleEnds.coincident,?_⟩
  rintro ⟨U,hU,hu⟩
  let W := {t | ∀ i, Escapes (E.q i) → RegularImageGerm (E.q i t) (map (E.q i) (𝓝 t)) 1}
  have hW : W ∈ 𝓝[≠] (0:ℂ) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : Escapes (E.q i)
    · have h := V.eventually_regularImageGerm_of_escapes hs hΓ hl zero_lt_one (E.holomorphic i) hi
      exact (h.and (hc i hi)).mono fun _ h _ => h.1 h.2
    exact .of_forall fun _ h => (hi h).elim
  refine ⟨U ∩ W,inter_mem hU hW,fun i hi t ht _ => ht.2.2 i hi,fun i j hi hj t ht s hs' => ?_⟩
  exact hu i j hi hj t ⟨ht.1,ht.2.1⟩ s ⟨hs'.1,hs'.2.1⟩

include hl hp in
theorem torsionFree_finite_singular_iff_coincident_ends
    (hfree : ∀ e ∈ Γ, IsOfFinOrder e → e = 1) :
    let S := closure (V.domainPeriodImage hΓ (V.hodgeDomain x) (whole X))
    {b ∈ S | ¬ ∃ k, Regular S b k}.Finite ↔ CoincidentEnds E.q := by
  apply V.finite_singular_iff_coincident_ends hs hΓ hl hp E
  exact fun _ _ => .of_forall fun _ => .of_forall fun _ => by
    simp only [V.periodStabilizerCount_of_torsionFree hs hΓ hl hfree,le_refl]

end Variation
end ZilberPink.Coordinates
