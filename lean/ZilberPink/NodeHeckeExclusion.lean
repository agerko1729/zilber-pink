import ZilberPink.NodeHeckeReduction
import ZilberPink.IsogenyHeightIndex

/-!
# Absence of a rational period match at the off-diagonal nodes

The two j-values are 2432 plus or minus 384 times the
square root of two. Modulo seven, precisely one of the
two values becomes 1728.
-/

namespace ZilberPink.Legendre

noncomputable section

namespace CM.Node

variable {a b : ℂ}

theorem not_correspondence_offDiagonal (he : a+b = 4864) (hs : (a-2432)^2 = 2*384^2)
    {N : ℕ} (hN : 0 < N) : ¬ Correspondence N a b := by
  have ha : a ∈ O := by
    have hu : IsIntegral ℤ ((a-2432)^2) := by
      rw [hs]
      exact O.mul_mem (O.natCast_mem 2) (O.pow_mem (O.natCast_mem 384) 2)
    have hv : a-2432 ∈ O := hu.of_pow (by decide : 0 < 2)
    simpa using O.add_mem hv (O.natCast_mem 2432)
  have hb : b ∈ O := by
    rw [show b = 4864-a by linear_combination he]
    exact O.sub_mem (O.natCast_mem 4864) ha
  let x : O := ⟨a,ha⟩
  let y : O := ⟨b,hb⟩
  have hp : (1728-x)*(1728-y) = 7*28672 := by
    apply Subtype.ext
    change (1728-a)*(1728-b) = 7*28672
    linear_combination (a-1728)*he - hs
  have ht : (x-1728)+(y-1728) = 7*201+1 := by
    apply Subtype.ext
    change (a-1728)+(b-1728) = 7*201+1
    linear_combination he
  intro hc
  obtain ⟨K,hK,hD,hC,⟨f⟩⟩ := exists_reduction Nat.prime_seven
  have h₇ : (7 : K) = 0 := CharP.cast_eq_zero K 7
  have h := elliptic_reduction_iff hN f (a:=x) (b:=y) hc
  have hh := congrArg f hp
  simp only [map_mul,map_sub,map_ofNat,h₇,zero_mul,mul_eq_zero,sub_eq_zero] at hh
  have hx : f x = 1728 := hh.elim Eq.symm fun e => h.mpr e.symm
  have hy : f y = 1728 := h.mp hx
  have hk := congrArg f ht
  simp only [map_add,map_sub,map_mul,map_one,map_ofNat,h₇,zero_mul,zero_add,hx,hy,sub_self,zero_ne_one] at hk

end CM.Node

theorem not_periodMatch_offDiagonal {x y : ℂ} (hx₀ : x ≠ 0) (hx₁ : x ≠ 1) (hy₀ : y ≠ 0) (hy₁ : y ≠ 1)
    (he : jInvariant x + jInvariant y = 4864) (hs : (jInvariant x-2432)^2 = 2*384^2) : ¬ PeriodMatch x y := by
  intro hm
  have hx : x ∉ twice := by simp [twice,hx₀,hx₁]
  have hy : y ∉ twice := by simp [twice,hy₀,hy₁]
  obtain ⟨N,hN,h⟩ := (IsogenyHeight.periodMatch_iff_correspondence hx hy).mp hm
  exact CM.Node.not_correspondence_offDiagonal he hs hN h

end
end ZilberPink.Legendre
