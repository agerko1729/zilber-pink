import ZilberPink.SpinPinTrace
import ZilberPink.SpinJetRay

/-! The projective differences along matching conic arcs satisfy the product rule after removal of their trace. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Pin

structure Patch (Q : Square 3 ℚ) (v : ℂ → Vec 3) (D : ℂ → Mat 3) (x : ℂ) where
  U : Set ℂ
  L : Set (Mat 3)
  near_x : U ∈ 𝓝 x
  near_one : L ∈ 𝓝 (1:Mat 3)
  nonzero : v x ≠ 0
  anchor : RationalChange 3 → ℂ
  reach : ∀ g, Isom Q g → g.l ∈ L → anchor g ∈ U ∧ rayMatch v g.l x (anchor g)
  value : ∀ g, Isom Q g → g.l ∈ L → ∀ t ∈ U, ∀ s ∈ U, rayMatch v g.l t s →
    deltaAction (clean D) g.l t s = deltaAction (clean D) g.l x (anchor g)

namespace Patch

variable {Q : Square 3 ℚ} {v : ℂ → Vec 3} {D : ℂ → Mat 3} {x : ℂ} (P : Patch Q v D x)

def slope (g : RationalChange 3) := deltaAction (clean D) g.l x (P.anchor g)

theorem trace_fixed {g : RationalChange 3} (hg : Isom Q g) (hl : g.l ∈ P.L) (hf : Fix v P.U g) :
    (P.slope g).trace = 0 := by
  obtain ⟨t,ht,he⟩ := hf
  rw [slope,←P.value g hg hl t ht t ht he,deltaAction,trace_sub,trace_mul_comm,sub_self]

theorem product {g h : RationalChange 3} (hg : Isom Q g) (hh : Isom Q h)
    (ha : g.l ∈ P.L) (hb : h.l ∈ P.L) (hc : (g*h).l ∈ P.L) :
    P.slope (g*h) = P.slope g * h.l + g.l * P.slope h := by
  obtain ⟨hs,hx⟩ := P.reach h hh hb
  obtain ⟨ht,hy⟩ := P.reach (g*h) (hg.mul hh) hc
  have hz : rayMatch v g.l (P.anchor h) (P.anchor (g*h)) := by
    have he := hy.mul (hx.reverse P.nonzero)
    rwa [show (g*h).l = g.l*h.l from rfl,mul_assoc,h.lv,mul_one] at he
  have hv : deltaAction (clean D) g.l (P.anchor h) (P.anchor (g*h)) = P.slope g :=
    P.value g hg ha _ hs _ ht hz
  rw [←hv,slope,slope,show (g*h).l = g.l*h.l from rfl]
  simp only [deltaAction,sub_mul,mul_sub,mul_assoc]
  abel

end Patch
end Pin

end
end ZilberPink.Fuchsian.SpinSquare
