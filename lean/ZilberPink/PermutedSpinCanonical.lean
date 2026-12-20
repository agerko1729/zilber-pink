import ZilberPink.PermutedSpinPinned
import ZilberPink.SpinInnerAgrees
import ZilberPink.SpinInnerChange

/-! Canonical local solutions in a permuted family of ternary ideals. -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation Infinitesimal DiskFlow
variable {r : ℕ} {P : Finset ℂ} {W : Variation (model P) r} {ι : Type} [Fintype ι]
variable {i j : Space P} {δ : ArithmeticDerivation} {x : ℂ} {A B F G : ℂ → Mat r}
variable {C : Realization W A}

theorem remark_exact (hx : x ∉ P) (hi : ∀ᶠ t in 𝓝 x, Agrees C i t) (hj : ∀ᶠ t in 𝓝 x, Agrees C j t) :
    ∃ R : RationalChange r, (∀ᶠ t in 𝓝 x, ∃ u : line P t ∈ W.patch i, ∃ v : line P t ∈ W.patch j,
      W.transition v u = R) ∧ C.C j =ᶠ[𝓝 x] fun t => C.C i t * R.v := by
  obtain ⟨hu,_⟩ := hi.self_of_nhds
  obtain ⟨hv,_⟩ := hj.self_of_nhds
  let R := W.transition hv hu
  have hr : ∀ᶠ t in 𝓝 x, ∃ u : line P t ∈ W.patch i, ∃ v : line P t ∈ W.patch j, W.transition v u = R := by
    filter_upwards [hi,hj,(line_curve P).near hx (W.locallyConstant _ _ _ hv hu)] with t ht hs he
    obtain ⟨u,_⟩ := ht
    obtain ⟨v,_⟩ := hs
    refine ⟨u,v,RationalChange.eq_of_left_eq ?_⟩
    exact congrArg (fun T : Square r ℤ => T.map (Int.castRingHom ℂ)) he
  refine ⟨R,hr,?_⟩
  filter_upwards [hi,hj,hr] with t h₁ h₂ ht
  obtain ⟨u,hu⟩ := h₁
  obtain ⟨v,hv⟩ := h₂
  obtain ⟨_,_,he⟩ := ht
  rw [hv,hu,Matrix.mul_assoc,←he]
  congr 1
  change (W.change _ _ _).map (Int.castRingHom ℂ) =
    (W.change _ _ _).map (Int.castRingHom ℂ) * (W.change _ _ _).map (Int.castRingHom ℂ)
  rw [←Matrix.map_mul,W.cocycle _ _ _ _ (W.covers _) u v]

theorem discrepancy_difference {B' : ℂ → Mat r} (hf : ∀ᶠ t in 𝓝 x, Fundamental A F t)
    (hb : ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) B t)
    (hb' : ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) B' t) :
    ∃ E, (∀ᶠ t in 𝓝 x, discrepancy δ F B t - discrepancy δ F B' t = E) ∧ (E = 0 → B x = B' x) := by
  let H := fun t => B' t - B t
  let E := (F x)⁻¹ * H x * F x
  have hg : ∀ᶠ t in 𝓝 x, Between A A H t := by
    filter_upwards [hb,hb'] with t ht ht'
    refine (ht'.sub ht).congr_deriv ?_
    simp only [H,sub_mul,mul_sub]
    abel
  have hh : H =ᶠ[𝓝 x] connect F F E := connected_germ hf hf hg
  refine ⟨E,?_,fun h => ?_⟩
  · filter_upwards [hh,hf] with t ht hn
    have hu := isUnit_iff_ne_zero.mpr hn.1
    calc
      _ = (F t)⁻¹ * H t * F t := by
        simp only [discrepancy,H,mul_sub,sub_mul,mul_assoc]
        abel
      _ = E := by
        rw [ht,connect]
        simp only [mul_assoc,(F t).nonsing_inv_mul hu,mul_one,(F t).nonsing_inv_mul_cancel_left _ hu]
  have h₀ := hh.self_of_nhds
  rw [connect,h,mul_zero,zero_mul] at h₀
  exact (sub_eq_zero.mp h₀).symm

namespace Blocks

def Canonical (K : Blocks W ι) (C : Realization W A) (δ : ArithmeticDerivation) (B : ℂ → Mat r) (x : ℂ) : Prop :=
  ∃ i, (∀ᶠ t in 𝓝 x, Agrees C i t ∧ Fundamental A (C.C i) t) ∧ K.Pinned i (discrepancy δ (C.C i) B) x

variable {K : Blocks W ι}

theorem Canonical.near (h : K.Canonical C δ B x) : ∀ᶠ t in 𝓝 x, K.Canonical C δ B t := by
  obtain ⟨i,hi,h⟩ := h
  filter_upwards [hi.eventually_nhds,h.near] with t ht hu
  exact ⟨i,ht,hu⟩

end Blocks
end
end ZilberPink.Fuchsian.SpinSquare.Permuted
