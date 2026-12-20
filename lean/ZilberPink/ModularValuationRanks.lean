import ZilberPink.ModularValuationPattern
import ZilberPink.EllipticFactorClasses

/-! On the shifted reciprocal curve at most one non-CM isogeny class can be lost. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Set Function Filter
open scoped Topology
noncomputable section

open Coordinates Factors DisjointCusp

variable {I : Type} {a c u : I → ℂ}

def OnCurve (a c u : I → ℂ) : Prop :=
  (∀ i, u i ∉ twice ∧ jInvariant (u i) = c i) ∨ ∃ t, Follows a c u t

theorem free_of_places (hu : ∀ i, u i ∉ twice)
    (he : ∀ i, ∃ V : ValuationSubring ℂ, ∀ k, jInvariant (u k) ∉ V ↔ k = i) : Free u := by
  constructor
  · intro i hi
    obtain ⟨V,h⟩ := he i
    exact (h i).mpr rfl (Follows.integral V hi)
  intro i j hij hm
  obtain ⟨V,h⟩ := he i
  haveI : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  exact hij ((h j).mp (mt (periodMatch_iff V.toSubring (hu i) (hu j) hm).mpr ((h i).mpr rfl))).symm

variable (H : Pattern a c)
include H

theorem Pattern.free_infinity (he : ∀ i, u i ∉ twice ∧ jInvariant (u i) = c i) : Free u := by
  refine free_of_places (fun i => (he i).1) fun i => ?_
  obtain ⟨V,h,_,_⟩ := H.pairs i i
  exact ⟨V,fun k => by rw [(he k).2,h,or_self]⟩

theorem Pattern.exists_free : ∃ v : I → ℂ, Free v := by
  choose v h₀ h₁ hv using fun i => exists_jInvariant (c i)
  exact ⟨v,H.free_infinity fun i => ⟨by simp [twice,h₀ i,h₁ i],hv i⟩⟩

theorem Pattern.rank_bound [Finite I] (hi : 3 ≤ Nat.card I) (hu : OnCurve a c u) :
    Nat.card I ≤ (parameterClasses u).ncard + 1 := by
  rcases hu with h|⟨t,h⟩
  · rw [(H.free_infinity h).rank];omega
  obtain ⟨v,hv⟩ := H.exists_free
  by_contra! hn
  have hk : (parameterClasses u).ncard + 2 ≤ (parameterClasses v).ncard := by rw [hv.rank];omega
  have inj {n : ℕ} {e : Fin n → I} (he : Free (v ∘ e)) : Injective e := by
    intro i j hij
    by_contra hd
    apply he.2 i j hd
    change PeriodMatch (v (e i)) (v (e j))
    rw [hij]
    exact Related.refl _
  rcases exists_witness (hv.rank.symm ▸ hi) hk with ⟨e,he,hh⟩|⟨e,he,hh⟩
  · exact h.three H (i:=e 0) (j:=e 1) (k:=e 2) ((inj he).ne (by decide))
      ((inj he).ne (by decide)) ((inj he).ne (by decide)) hh.1 hh.2
  exact h.four H (i:=e 0) (j:=e 1) (k:=e 2) (l:=e 3)
    ((inj he).ne (by decide)) ((inj he).ne (by decide)) ((inj he).ne (by decide))
    ((inj he).ne (by decide)) ((inj he).ne (by decide)) ((inj he).ne (by decide)) hh.1 hh.2

end
end ZilberPink.Legendre.ModularValuation
