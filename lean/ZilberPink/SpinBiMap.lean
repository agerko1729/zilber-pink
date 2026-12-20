import ZilberPink.PermutedSpinGraph
import ZilberPink.SpinCrossRay

/-!
# Singular comparisons between different moving ternary summands
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

open Matrix Infinitesimal
open scoped Matrix.Norms.Frobenius
variable {δ : ArithmeticDerivation} {x : ℂ} {F : ℂ → Mat r} {N : Mat r} {n : ℕ}

open AffineLine PlaneVariation
variable {P : Finset ℂ} {W : Variation (model P) r} {i : Space P}
    {a b : Fin 3 → ℤ} {H H' : ℂ → Mat 3} {v w : ℂ → Vec 3} {s t : ℂ} {R : RationalChange 3}
    {L T : Block r}

def insert (L T : Block r) (B : Mat 3) : Mat r := T.proj.sectionMap * B * L.proj.q

def restrict (L T : Block r) (B : Mat r) : Mat 3 := T.proj.q * B * L.proj.sectionMap

theorem restrict_insert (L T : Block r) (B : Mat 3) : restrict L T (insert L T B) = B := by
  simp only [restrict,insert,Matrix.mul_assoc,L.proj.right_inv,Matrix.mul_one]
  rw [←Matrix.mul_assoc,T.proj.right_inv,Matrix.one_mul]

theorem rational (L T : Block r) (R : RationalChange 3) (σ : ℂ ≃+* ℂ) :
    (insert L T R.l).map σ = insert L T R.l := by
  simp only [insert,Matrix.map_mul,L.proj.rational_q,T.proj.rational_section,R.map_l_aut]

theorem intertwines (ht : L.Good W i a H v t) (hu : T.Good W i b H' w s)
    (he : Cross.Similarity L.Q T.Q R) (hm : Cross.Match v w R.l t s) :
    WeightZeroMap (insert L T R.l) W.label (W.H i (line P t)) W.label (W.H i (line P s)) := by
  obtain ⟨c,hc⟩ := hm
  obtain ⟨_,_,hf,hv⟩ := ht
  obtain ⟨_,_,hg,hw⟩ := hu
  have hq : R.l.mulVec (v t) ∈ piece b (H' s) 1 := hc.symm ▸ FiniteMonodromy.columns_smul hw.highest c
  intro z hz
  have hR := he.torus hf.1 hg.1 hv.shape hw.shape hv.nonzero hv.highest hq z
  have hr : R.l * torusOperator 0 a (H t) z = torusOperator 0 b (H' s) z * R.l := by
    rw [←hR,RationalChange.act,mul_assoc,R.vl,mul_one]
  rw [insert,Matrix.mul_assoc,hf.2.1 z hz,←Matrix.mul_assoc,Matrix.mul_assoc T.proj.sectionMap,hr,
    ←Matrix.mul_assoc T.proj.sectionMap,hg.2.2 z hz,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc]

theorem restricts (ht : L.Good W i a H v t) (hs : T.Good W i b H' w s)
    (h : MapsTo N.mulVec (step W.label (W.H i (line P t)) 1) (step W.label (W.H i (line P s)) 1)) :
    Cross.Match v w (restrict L T N) t s := by
  have hu := ht.2.2.1.2.2.maps_piece ht.2.2.1.1.basis (W.polarized _ _ ht.2.1).basis 1 ht.2.2.2.highest
  have hp := hs.2.2.1.2.1.maps_step (W.polarized _ _ hs.2.1).basis hs.2.2.1.1.basis 1 (h (piece_le_step le_rfl hu))
  rw [mulVec_mulVec,mulVec_mulVec] at hp
  exact highest_multiple hs.2.2.1.1 hs.2.2.2.shape hs.2.2.2.nonzero hs.2.2.2.highest hp
end
end ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks
