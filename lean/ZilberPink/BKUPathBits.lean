import ZilberPink.BKUPathHeight
import ZilberPink.BKUPathRational

/-!
# Detector bits along the same paths used for escaping samples

For a principal open defined over the algebraic numbers the
reference marking and all paths can be fixed before the bit
bound, the test subset, or the arithmetic points are given.
-/

namespace ZilberPink.Coordinates.AffinePrincipal

open Set Filter PunctureChain PrimeChart MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {d r : ℕ} {p : Pol d} {hp : p ≠ 0}

open Tensor Tensor.BKUDetector

variable {V : Variation (obj p hp).M r} {z : (obj p hp).X} {γ : PathChoice z}

private theorem maximal_point (V : Variation (obj p hp).M r) (x : (obj p hp).X) :
    V.dimPointLie x = V.data.g ((obj p hp).M.pointsOf (fun _ => x) 0) := by
  obtain ⟨y,hy,hm⟩ := (V.group_isGreatest ((obj p hp).M.pointsOf (fun _ => x) 0)).1
  rwa [show y = x from hy] at hm

def pathMark (V : Variation (obj p hp).M r) (γ : PathChoice z) (x : (obj p hp).X) :
    V.GenericMark z ((obj p hp).M.pointsOf (fun _ => x) 0) :=
  ⟨x,mem_singleton x,maximal_point V x,V.transportChange (γ x),V.transportChange_integral _,
    V.transportChange_isometry _⟩

theorem ControlledPaths.point_height (hγ : ControlledPaths V γ) (ha : ArithmeticProjection.Algebraic p) :
    ∃ C N : ℕ, ∀ᶠ k : ℕ in atTop, ∀ x, let Z := (obj p hp).M.pointsOf (fun _ => x) 0
      Z ∈ (obj p hp).M.chartBounded k →
      (pathMark V γ x).height ≤ k^N * V.intrinsicHeight Z ∧ V.intrinsicHeight Z ≤ C * (pathMark V γ x).height := by
  obtain ⟨C,N,h⟩ := hγ.arithmetic_height ha
  refine ⟨C,N,?_⟩
  filter_upwards [h] with k hk x Z hZ
  obtain ⟨y,hy,hv⟩ := hk Z hZ
  change y = x at hy
  subst y
  obtain ⟨δ,hδ,_,hh⟩ := hv x (mem_singleton _) (maximal_point V x)
  have he : δ = .refl _ := Path.ext (funext fun t => hδ (mem_range_self t))
  have ht : V.transportChange (δ.trans (γ x)) = V.transportChange (γ x) := by
    rw [he,V.transportChange_trans_mul,V.transportChange_refl,mul_one]
  have hf : (V.transportedFrame (δ.trans (γ x))).val = (pathMark V γ x).frame :=
    congrArg (fun e : RationalChange r => e.l * V.H x x) ht
  rw [hf] at hh
  exact hh

theorem ControlledPaths.marked_bits (hγ : ControlledPaths V γ) (ha : ArithmeticProjection.Algebraic p)
    {A : Set (obj p hp).X} (h : V.MarkedPointBits A) :
    ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ b : ℕ in atTop, ∀ x ∈ A,
      (obj p hp).M.pointsOf (fun _ => x) 0 ∈ (obj p hp).M.chartBounded b →
        (pathMark V γ x).height ≤ 2^H b := by
  obtain ⟨y,H,hH,hb⟩ := h
  obtain ⟨C,hC⟩ := V.intrinsicHeight_le_mark (obj p hp).smooth y
  obtain ⟨_,N,hN⟩ := hγ.point_height ha
  refine ⟨fun b => bandBits b * N + C + H b,
    (((subpower_bandBits tendsto_id).mul (subpower_const tendsto_id _)).add tendsto_id
      (subpower_const tendsto_id _)).add tendsto_id hH,?_⟩
  filter_upwards [hb,hN] with b hb hN x hx hZ
  obtain ⟨t,ht⟩ := hb x hx hZ
  let u := pathMark V γ x
  have hs : u.height ≤ 2^(bandBits b * N + C + H b) := calc
    _ ≤ b^N * V.intrinsicHeight _ := (hN x hZ).1
    _ ≤ b^N * (C*t.height) := Nat.mul_le_mul_left _ (hC _ t)
    _ ≤ 2^(bandBits b * N) * (2^C * 2^H b) :=
      Nat.mul_le_mul (Legendre.IsogenyHeight.bits_power b N) (Nat.mul_le_mul Nat.lt_two_pow_self.le ht)
    _ = _ := by rw [pow_add,pow_add,mul_assoc]
  exact hs

/-- The marking and the tensor format are fixed in advance. -/
def ChosenPointBits (V : Variation (obj p hp).M r) (γ : PathChoice z) (A : Set (obj p hp).X) : Prop :=
  ∃ H : ℕ → ℕ, Subpower atTop H id ∧ ∀ᶠ b : ℕ in atTop, ∀ x ∈ A,
    (obj p hp).M.pointsOf (fun _ => x) 0 ∈ (obj p hp).M.chartBounded b →
      Short (pathMark V γ x).group V.testFormat.1 V.testFormat.2 (2^H b)

theorem ControlledPaths.shortPointBits_iff (hγ : ControlledPaths V γ) (ha : ArithmeticProjection.Algebraic p)
    (hw : V.weight = 0) (A : Set (obj p hp).X) :
    V.ShortPointBits A ↔ ChosenPointBits V γ A := by
  constructor
  · intro h
    obtain ⟨H,hH,hb⟩ := hγ.marked_bits ha (h.marked hw)
    refine ⟨H,hH,?_⟩
    filter_upwards [hb] with b hb x hx hZ
    let u := pathMark V γ x
    have hs := hb x hx hZ
    change pointBasisHeight V.weight V.label u.frame ≤ _ at hs
    rw [hw] at hs
    simpa only [Variation.GenericMark.group,Variation.testFormat,hw,Nat.cast_pow,Nat.cast_ofNat] using
      short_of_pointHeight u.polarized.basis hs
  · rintro ⟨H,hH,h⟩
    apply Variation.ShortPointBits.of_format z hH
    filter_upwards [h] with b hb x hx Z hZ
    exact ⟨pathMark V γ x,hb x hx hZ⟩


end
end ZilberPink.Coordinates.AffinePrincipal
