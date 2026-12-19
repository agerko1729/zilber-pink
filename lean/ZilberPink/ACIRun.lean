import ZilberPink.ACIFinite
import ZilberPink.PolarizedQuotient
import ZilberPink.NGComplex
import Mathlib.GroupTheory.OrderOfElement

/-!
# Testing finite order near a quotient point

Bounded distortion for sufficiently many consecutive
powers forces two conjugate integral matrices to
coincide. The number of powers is uniform in a
neighborhood of the given point.
-/

namespace ZilberPink.Coordinates.DiskMetric

open Set Filter Matrix
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)}

private theorem finite_order_of_run {G : Type*} [Group G] (T e : G) (K : Finset G)
    (h : ∀ m ≤ K.card, e * T^m * e⁻¹ ∈ K) : IsOfFinOrder T := by
  classical
  by_contra hn
  have hi := injective_pow_iff_not_isOfFinOrder.mpr hn
  let f : Fin (K.card + 1) → K := fun i => ⟨e * T^i.val * e⁻¹,h _ (Nat.lt_succ_iff.mp i.isLt)⟩
  have hf : Function.Injective f := by
    intro i j he
    have hh : e * T^i.val * e⁻¹ = e * T^j.val * e⁻¹ := congrArg Subtype.val he
    exact Fin.ext (hi (mul_left_cancel (mul_right_cancel hh)))
  have hcard := Fintype.card_le_of_injective f hf
  simp at hcard

theorem isOfFinOrder_of_conjugate {G : Type*} [Group G] (T e : G)
    (h : IsOfFinOrder (e * T * e⁻¹)) : IsOfFinOrder T := by
  let E := MulAut.conj e
  have hh : IsOfFinOrder (E.toMonoidHom T) := h
  exact (Function.Injective.isOfFinOrder_iff (f := E.toMonoidHom) E.injective).mp hh

theorem finite_order_near
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hI : ∀ e ∈ Γ, e.integral) (b : PolarizedQuotient w a Q Γ) (L : ℝ) :
    ∃ N : ℕ, ∀ᶠ y in 𝓝 b, ∀ T ∈ Γ, ∀ H : Mat r, ∀ hH : Polarized w a Q H,
      PolarizedQuotient.mk Γ ⟨H,hH.mem_polarizedFrames⟩ = y →
      (∀ m ≤ N, ∀ v, star v = v → sq w a Q H ((T^m).l.mulVec v) ≤ L * sq w a Q H v) →
      IsOfFinOrder T := by
  obtain ⟨B,rfl⟩ := Quotient.exists_rep b
  obtain ⟨K,hK⟩ := finite_changes_near B L
  refine ⟨K.card,?_⟩
  filter_upwards [(PolarizedQuotient.isOpenQuotientMap Γ hQ).isOpenMap.image_mem_nhds hK] with y hy T hT H hH he hb
  obtain ⟨D,hD,hd⟩ := hy
  obtain ⟨e,he,hstep⟩ := (PolarizedQuotient.mk_eq_iff Γ _ _).mp (he.trans hd.symm)
  obtain ⟨_,C,hC,hc⟩ := D.property
  have hf : e ∈ integralFlagTransports a Q Q H C :=
    ⟨hI _ he,hQ _ he,fun p => (hstep p).symm.trans (hc p)⟩
  have heq (v) : sq w a Q C (e.l.mulVec v) = sq w a Q H v := quadratic_weilForm_transport hH hC hf v
  apply finite_order_of_run T e K
  intro m hm
  refine hD _ hC hc _ (hI _ (Γ.mul_mem (Γ.mul_mem he (Γ.pow_mem hT _)) (Γ.inv_mem he))) ?_
  intro v hv
  let u := e⁻¹.l.mulVec v
  have hu : star u = u := by unfold u; rw [RationalChange.star_mulVec_l,hv]
  have hv' : e.l.mulVec u = v := by
    unfold u
    rw [mulVec_mulVec,← RationalChange.mul_l,mul_inv_cancel,RationalChange.one_l,one_mulVec]
  rw [RationalChange.mul_l,RationalChange.mul_l,← mulVec_mulVec,← mulVec_mulVec,heq]
  exact (hb m hm u hu).trans_eq (by rw [← heq,hv'])

end ZilberPink.Coordinates.DiskMetric
