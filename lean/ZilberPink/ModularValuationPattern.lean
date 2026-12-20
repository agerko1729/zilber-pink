import ZilberPink.ModularValuationTransport
import ZilberPink.ModularValuationPrime
import ZilberPink.DisjointCuspClass

/-! Sufficient local denominator conditions on shifted reciprocal graphs. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Set Function Filter
open scoped Topology
noncomputable section

open Coordinates Factors DisjointCusp
variable {I : Type} {a c u : I → ℂ}

/-- The i-th invariant is cᵢ + 1/(t − aᵢ). At each of the first
places the poles have distinct reductions and at most two shifts
are nonintegral. At each of the second places a specified pair of
poles have the same reduction and exactly one shift is nonintegral. -/
structure Pattern (a c : I → ℂ) : Prop where
  pairs : ∀ i j, ∃ V : ValuationSubring ℂ,
    (∀ k, c k ∉ V ↔ k = i ∨ k = j) ∧ (∀ k l, k ≠ l → a k - a l ∉ V.nonunits) ∧ ∀ k, (a k)⁻¹ ∈ V
  triples : ∀ i j, i ≠ j → ∃ V : ValuationSubring ℂ,
    (∀ k, c k ∉ V ↔ k = i) ∧ a i - a j ∈ V.nonunits ∧ ∀ k, k ≠ i → k ≠ j → a j - a k ∉ V.nonunits

def Follows (a c : I → ℂ) (u : I → ℂ) (t : ℂ) : Prop :=
  ∀ i, u i ∉ twice ∧ t ≠ a i ∧ jInvariant (u i) = c i + (t-a i)⁻¹

namespace Follows
variable {t : ℂ} (h : Follows a c u t) (V : ValuationSubring ℂ) {i j k l : I}

include h in
theorem shifted (hi : (t-a i)⁻¹ ∈ V) : jInvariant (u i) ∈ V ↔ c i ∈ V := by
  rw [(h i).2.2]
  exact ⟨fun hv => by simpa using V.toSubring.sub_mem hv hi,fun hc => V.toSubring.add_mem hc hi⟩

include h in
theorem outside (hi : c i ∈ V) : jInvariant (u i) ∈ V ↔ (t-a i)⁻¹ ∈ V := by
  rw [(h i).2.2]
  exact ⟨fun hv => by simpa using V.toSubring.sub_mem hv hi,fun hc => V.toSubring.add_mem hi hc⟩

include h in
theorem same (he : PeriodMatch (u i) (u j)) : jInvariant (u i) ∈ V ↔ jInvariant (u j) ∈ V := by
  haveI : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  exact periodMatch_iff V.toSubring (h i).1 (h j).1 he

theorem integral (he : u i ∈ exceptional) : jInvariant (u i) ∈ V := by
  haveI : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  exact mem_of_exceptional V.toSubring he

include h in
theorem mismatch (hi : c i ∉ V) (hj : c j ∈ V) (he : PeriodMatch (u i) (u j)) :
    (t-a i)⁻¹ ∉ V ∨ (t-a j)⁻¹ ∉ V := by
  by_contra! hu
  exact hi ((h.shifted V hu.1).mp ((h.same V he).mpr ((h.shifted V hu.2).mpr hj)))

variable (H : Pattern a c)
include h H

theorem three (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : u i ∈ exceptional ∨ PeriodMatch (u i) (u k))
    (hj : u j ∈ exceptional ∨ PeriodMatch (u j) (u k)) : False := by
  obtain ⟨V,hc,ha,_⟩ := H.pairs i j
  have h₁ := (hc i).mpr (Or.inl rfl)
  have h₂ := (hc j).mpr (Or.inr rfl)
  have h₃ : c k ∈ V := not_not.mp (mt (hc k).mp (not_or.mpr ⟨hik.symm,hjk.symm⟩))
  have eij := one_pole V (x:=t) (ha i j hij)
  have eik := one_pole V (x:=t) (ha i k hik)
  have ejk := one_pole V (x:=t) (ha j k hjk)
  rcases hi with hi|hi
  · have hn : (t-a i)⁻¹ ∉ V := fun ha => h₁ ((h.shifted V ha).mp (integral V hi))
    rcases hj with hj|hj
    · exact h₂ ((h.shifted V (eij.resolve_left hn)).mp (integral V hj))
    exact (h.mismatch V h₂ h₃ hj).elim (· (eij.resolve_left hn)) (· (eik.resolve_left hn))
  rcases hj with hj|hj
  · have hn : (t-a j)⁻¹ ∉ V := fun ha => h₂ ((h.shifted V ha).mp (integral V hj))
    exact (h.mismatch V h₁ h₃ hi).elim (· (eij.resolve_right hn)) (· (ejk.resolve_left hn))
  obtain ⟨B,hb,he,hl⟩ := H.triples i j hij
  have hj' := h.outside B (not_not.mp (mt (hb j).mp hij.symm))
  have hk' := h.outside B (not_not.mp (mt (hb k).mp hik.symm))
  have hp := same_pole B he (h i).2.1 (h j).2.1
  have hm := hj'.symm.trans ((h.same B hj).trans hk')
  have hn := (one_pole B (x:=t) (hl k hik.symm hjk.symm)).elim id hm.mpr
  exact ((hb i).mpr rfl) ((h.shifted B (hp.mpr hn)).mp ((h.same B hi).mpr (hk'.mpr (hm.mp hn))))

theorem four (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    (he : PeriodMatch (u i) (u j)) (hf : PeriodMatch (u k) (u l)) : False := by
  obtain ⟨V,hc,ha,_⟩ := H.pairs i k
  have hm := h.mismatch V ((hc i).mpr (Or.inl rfl)) (not_not.mp (mt (hc j).mp (not_or.mpr ⟨hij.symm,hjk⟩))) he
  have hn := h.mismatch V ((hc k).mpr (Or.inr rfl)) (not_not.mp (mt (hc l).mp (not_or.mpr ⟨hil.symm,hkl.symm⟩))) hf
  rcases hm with hm|hm <;> rcases hn with hn|hn
  · exact (one_pole V (ha i k hik)).elim hm hn
  · exact (one_pole V (ha i l hil)).elim hm hn
  · exact (one_pole V (ha j k hjk)).elim hm hn
  · exact (one_pole V (ha j l hjl)).elim hm hn
end Follows

end
end ZilberPink.Legendre.ModularValuation
