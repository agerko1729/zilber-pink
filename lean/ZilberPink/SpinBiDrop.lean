import ZilberPink.SpinDimensionLine
import ZilberPink.SpinJointRay
import ZilberPink.SpinBiMap

/-!
# The orbit-drop criterion with prescribed local highest vectors
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

open scoped Matrix.Norms.Frobenius
open PlaneVariation Infinitesimal
variable {δ : ArithmeticDerivation} {i : Space P} {x : ℂ}

variable {ι : Type} [Fintype ι] (K : Blocks D.moving.variation ι)
    (hK : ∀ j, ∃ J, IsAtom J ∧ Supported D J (K.part j))

include hK in
theorem drop_iff_ray {a : ι → Fin 3 → ℤ} {H : ι → ℂ → Mat 3} {v : ι → ℂ → Vec 3}
    (hi : line P x ∈ D.moving.variation.patch i)
    (h : ∀ j, (K.part j).Good D.moving.variation i (a j) (H j) (v j) x) :
    D.moving.variation.pointOrbitRank (line P x) < D.moving.variation.data.a (whole _) ↔
      (∃ j, Joint.rank (h j).2.2.1.1 = 0) ∨ ∃ j k, j ≠ k ∧
        ∃ R : RationalChange 3, Cross.Similarity (K.part j).Q (K.part k).Q R ∧ Cross.Match (v j) (v k) R.l x x := by
  let F (j) : Dimension.Frame := ⟨a j,(K.part j).Q,H j x,(h j).2.2.1.1,(h j).2.2.2.shape⟩
  have hF : Dimension.Splits F (fun j => (K.part j).proj) D.moving.variation.label (D.moving.variation.H i (line P x)) :=
    ⟨fun j => (h j).2.2.1.2.1,fun j => (h j).2.2.1.2.2,K.total⟩
  rw [drop_iff_of_blocks D K hK hi hF]
  by_cases he : ∃ j, (F j).rank = 0
  · exact ⟨fun _ => .inl he,fun _ => .inl he⟩
  have h₁ (j) : (F j).rank = 1 := by
    have hb := (F j).bounds
    have hn : (F j).rank ≠ 0 := fun hj => he ⟨j,hj⟩
    omega
  have hm (j k) : (F j).Matches (F k) ↔ ∃ R : RationalChange 3,
      Cross.Similarity (K.part j).Q (K.part k).Q R ∧ Cross.Match (v j) (v k) R.l x x := by
    have hv := (h j).2.2.2
    have hu := (h k).2.2.2
    exact (Joint.rank_one_iff hv.polarized hu.polarized hv.shape hu.shape (h₁ j) (h₁ k)).symm.trans
      (Joint.rank_one_iff_ray hv.polarized hu.polarized hv.shape hu.shape (h₁ j) (h₁ k)
        hv.highest hv.nonzero hu.highest hu.nonzero)
  constructor
  · rintro (h₀|⟨j,k,hjk,_,_,hh⟩)
    · exact .inl h₀
    exact .inr ⟨j,k,hjk,(hm j k).mp hh⟩
  rintro (h₀|⟨j,k,hjk,hh⟩)
  · exact .inl h₀
  exact .inr ⟨j,k,hjk,h₁ j,h₁ k,(hm j k).mpr hh⟩

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
