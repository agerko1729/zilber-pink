import ZilberPink.ArithmeticFrameMatrix
import ZilberPink.ArithmeticFrameInverse
import ZilberPink.ArithmeticFrameDecode

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover MonoidAlgebra
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G]

/-- A single group-algebra frame gives a frame in every linear
representation of the deck group. -/
structure Frame (D : Deck M G) (h : M.IsArithmetic) where
  value : M.Ω → MonoidAlgebra ℂ G
  inverse : M.Ω → MonoidAlgebra ℂ G
  left : ∀ x, inverse x * value x = 1
  right : ∀ x, value x * inverse x = 1
  action : ∀ g x, value (D.act g x) = of ℂ G g * value x
  good : ∀ g, Good h (fun x => (value x).coeff g)
  inverse_regular : ∀ g, Regular M (fun x => (inverse x).coeff g)

theorem Deck.frame [ConnectedSpace M.Ω] [Finite G] (D : Deck M G) (h : M.IsArithmetic) :
    Nonempty (Frame D h) := by
  classical
  letI := Fintype.ofFinite G
  obtain ⟨t,d,⟨e⟩⟩ := Split.exists_factors G
  choose A hA hd hg using fun i => D.matrix_frame h (Split.factorHom e i) (Split.factor_algebraic e i)
  let U (x : M.Ω) : Split.Product d ℂ := fun i => A i x
  let V (x : M.Ω) : Split.Product d ℂ := fun i => (A i x)⁻¹
  let B := fun x => Split.decode e (U x)
  let C := fun x => Split.decode e (V x)
  have hb (x) : Split.extend e (B x) = U x := Split.extend_decode e _
  have hc (x) : Split.extend e (C x) = V x := Split.extend_decode e _
  refine ⟨⟨B,C,fun x => ?_,fun x => ?_,fun g x => ?_,fun g => ?_,fun g => ?_⟩⟩
  · apply Split.injective e
    rw [map_mul,hb,hc,map_one]
    exact funext fun i => (A i x).nonsing_inv_mul (isUnit_iff_ne_zero.mpr (hd i x))
  · apply Split.injective e
    rw [map_mul,hb,hc,map_one]
    exact funext fun i => (A i x).mul_nonsing_inv (isUnit_iff_ne_zero.mpr (hd i x))
  · apply Split.injective e
    rw [map_mul,hb,hb,Split.extend_of]
    exact funext fun i => hg i g x
  · simp only [B,Split.decode_apply]
    refine Good.sum _ fun j => ?_
    exact (hA j.1 j.2.1 j.2.2).mul (Good.const h _)
  · simp only [C,Split.decode_apply]
    refine Regular.sum _ fun j => ?_
    exact (Good.matrixInverse (hA j.1) (hd j.1) j.2.1 j.2.2).mul (Good.const h _).regular

namespace Frame
variable {D : Deck M G} {h : M.IsArithmetic} (A : Frame D h)

theorem regular (g : G) : Regular M (fun x => (A.value x).coeff g) := (A.good g).regular

theorem inverse_action (g : G) (x : M.Ω) : A.inverse (D.act g x) = A.inverse x * of ℂ G g⁻¹ := by
  have he : A.value (D.act g x) * (A.inverse x * of ℂ G g⁻¹) = 1 := by
    rw [A.action,mul_assoc,← mul_assoc (A.value x),A.right,one_mul,← map_mul,mul_inv_cancel,map_one]
  rw [← mul_one (A.inverse (D.act g x)),← he,← mul_assoc,A.left,one_mul]

end Frame
end
end ZilberPink.ArithmeticFrame
