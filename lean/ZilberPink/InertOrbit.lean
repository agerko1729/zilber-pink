import ZilberPink.InertCondition
import ZilberPink.RamifiedDatum

/-!
# Transitivity above an irreducible reduced fiber
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

open Separation

private theorem separable_unshear {p : Polynomial ℂ} {z : ℂ} (h : (p.comp (X+C z)).Separable) :
    p.Separable := by
  have he (q : Polynomial ℂ) : (q.comp (X+C z)).comp (X-C z) = q := by
    rw [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel,comp_X]
  change IsCoprime _ _ at h ⊢
  rw [derivative_comp,derivative_add,derivative_X,derivative_C,add_zero,one_mul] at h
  have hh := h.map (compRingHom (X-C z))
  change IsCoprime ((p.comp (X+C z)).comp (X-C z)) ((p.derivative.comp (X+C z)).comp (X-C z)) at hh
  rwa [he,he] at hh

private theorem transitive_unshear {E : CoeffField} {p : Polynomial ℂ} {z : ℂ}
    (h : Transitive E z (p.comp (X+C z))) : Transitive E z p := by
  intro x y hx hy
  have he (w : ℂ) : (p.comp (X+C z)).eval (w-z) = p.eval w := by simp
  obtain ⟨τ,hτ,hz,hx'⟩ := h (x-z) (y-z) ((he x).trans hx) ((he y).trans hy)
  rw [map_sub,hz] at hx'
  exact ⟨τ,hτ,hz,sub_left_inj.mp hx'⟩

variable {E : CoeffField} [NumberField E] {P : Ideal (𝓞 E)} {F : Polynomial (Polynomial (𝓞 E))} {d : ℕ}
    {k m : ℕ} {z : ℂ} {L : ℝ} (hs : Source P k m z L) (hp : P.IsPrime) (hk : (k:𝓞 E) ∈ P)
    (hm : 2 ≤ m) (h : Inert P F d)
include hs hp hk hm h

theorem Inert.orbit (hk' : 0 < k) :
    (fiber (base E) F z).Separable ∧ Transitive E z (fiber (base E) F z) := by
  have hn : P ≠ ⊥ := by
    intro hv
    rw [hv,Ideal.mem_bot] at hk
    exact hk'.ne' (Nat.cast_eq_zero.mp hk)
  rcases h.primeFiber (hp.isMaximal_of_ne_bot hn) with h|h
  · exact h.orbit hs hp hk hm hk'
  have ht := h.orbit hs hp hk hm hk'
  rw [shear_fiber] at ht
  exact ⟨separable_unshear ht.1,transitive_unshear ht.2⟩

theorem Inert.packet (hk' : 0 < k) (hg : Gaussian.field ≤ E)
    {A B : ℝ} (hA : 0 ≤ A) (hB : (Module.finrank ℚ E:ℝ)*m*A ≤ B) :
    PacketBound E z A B (fiber (base E) F z) :=
  packet_of_orbit hs h.pos (h.degree z) (h.orbit hs hp hk hm hk') hg hA hB

omit hs hp hk hm h

theorem Datum.Simultaneous.inert {T : Datum} {z : ℂ} {H K : ℝ} (h : T.Simultaneous z H K)
    {F : Polynomial (Polynomial (𝓞 T.E))} {n : ℕ} (hp : Inert T.P F n) :
    PacketBound T.E z H K (fiber (base T.E) F z) := by
  obtain ⟨m,_,hm,hs,hb,hH⟩ := h
  exact hp.packet hs T.prime T.mem hm T.pos T.gaussian hH hb

theorem Datum.Simultaneous.primeFiber {T : Datum} {z : ℂ} {H K : ℝ} (h : T.Simultaneous z H K)
    {F : Polynomial (Polynomial (𝓞 T.E))} {n : ℕ} (hp : PrimeFiber T.P F n) :
    PacketBound T.E z H K (fiber (base T.E) F z) := by
  obtain ⟨m,_,hm,hs,hb,hH⟩ := h
  exact hp.packet hs T.prime T.mem hm T.pos T.gaussian hH hb

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane
