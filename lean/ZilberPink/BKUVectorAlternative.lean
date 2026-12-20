import ZilberPink.BKUVectorDescent
import ZilberPink.BKUDetectorInput

/-!
# A quantitative alternative for integral Hodge vectors

The arithmetic obstruction is a single short vector. Its residue
agrees with that of a Hodge vector at the longer precision.
-/

namespace ZilberPink.Coordinates.Tensor.BKUDetector

open Matrix VectorBox
noncomputable section

variable {r m k : ℕ} {G : Set (Mat r)}

def width (r m k : ℕ) : ℕ := Fintype.card (Word r m k)

def Fixes (G : Set (Mat r)) (v : Word r m k → ℤ) : Prop :=
  Fixed G (fun i => (v i : ℂ))

def fixedSpace (G : Set (Mat r)) (m k : ℕ) : Submodule ℚ (Word r m k → ℚ) where
  carrier := {v | Fixed G (fun i => (v i : ℂ))}
  zero_mem' := by
    intro T _
    simp only [Pi.zero_apply,Rat.cast_zero]
    exact mulVec_zero _
  add_mem' := by
    intro u v hu hv T hT
    simp only [Pi.add_apply,Rat.cast_add]
    exact (mulVec_add _ _ _).trans (congrArg₂ (· + ·) (hu T hT) (hv T hT))
  smul_mem' := by
    intro c v hv T hT
    simp only [Pi.smul_apply,smul_eq_mul,Rat.cast_mul]
    exact (mulVec_smul _ (c:ℂ) _).trans (congrArg ((c:ℂ) • ·) (hv T hT))

theorem rational_mem_fixedSpace (v : Word r m k → ℤ) :
    rational v ∈ fixedSpace G m k ↔ Fixes G v := by
  change Fixed G (fun i => ((v i : ℚ) : ℂ)) ↔ _
  simp only [Rat.cast_intCast,Fixes]

theorem fixes_iff_hodge {a : Fin r → ℤ} {B : Mat r} (hB : B.det ≠ 0) (v : Word r m k → ℤ) :
    Fixes (pointGroup 0 a B) v ↔ (fun i => (v i:ℂ)) ∈ hodgeVectors 0 a B m k 0 := by
  rw [hodge_iff_fixed hB]
  exact ⟨fun h => ⟨fun i => ⟨v i,rfl⟩,h⟩,And.right⟩

def Congruent (L : ℕ) (u v : Word r m k → ℤ) : Prop :=
  ∀ i, (2:ℤ)^L ∣ u i - v i

def VectorLifting (G : Set (Mat r)) (m k L : ℕ) : Prop :=
  ∀ u v : Word r m k → ℤ, (∀ i, |u i| < (2:ℤ)^(width r m k * L)) →
    Fixes G v → Congruent ((width r m k+1)*L) u v → Fixes G u

theorem VectorLifting.short {L : ℕ} (h : VectorLifting G m k L) (hL : 0 < L) :
    Short G m k ((2:ℝ)^(width r m k * L)) := by
  have hp (d : ℕ) : ((2:ℕ)^L)^d = 2^(d*L) := by rw [← pow_mul,mul_comm]
  have ha : 2 ≤ (2:ℕ)^L := by simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < 2) hL
  let S := fixedSpace G m k
  have hs : ∀ w : Word r m k → ℤ, (∀ i, |w i| < (((2:ℕ)^L)^(Fintype.card (Word r m k)):ℕ)) →
      NearSpace S ((2^L)^(Fintype.card (Word r m k)+1)) w → rational w ∈ S := by
    rintro w hw ⟨v,hv,e⟩
    refine (rational_mem_fixedSpace _).mpr (h w v ?_ ((rational_mem_fixedSpace _).mp hv) ?_)
    · simpa only [hp,Nat.cast_pow,Nat.cast_ofNat,width] using hw
    · simpa only [hp,Nat.cast_pow,Nat.cast_ofNat,width,Congruent] using e
  apply short_iff_integer_span.mpr
  intro v hv
  have hh := span_of_lifting S (2^L) ha hs v ((rational_mem_fixedSpace v).mpr hv)
  rw [hp] at hh
  refine Submodule.span_mono ?_ hh
  rintro _ ⟨u,hu,hb,rfl⟩
  refine ⟨u,(rational_mem_fixedSpace u).mp hu,fun i => ?_,rfl⟩
  change |(u i:ℝ)| ≤ 2^(Fintype.card (Word r m k)*L)
  exact_mod_cast hb i

theorem short_or_congruent (G : Set (Mat r)) (m k : ℕ) {L : ℕ} (hL : 0 < L) :
    Short G m k ((2:ℝ)^(width r m k * L)) ∨
      ∃ u v : Word r m k → ℤ, (∀ i, |u i| < (2:ℤ)^(width r m k * L)) ∧
        Fixes G v ∧ Congruent ((width r m k+1)*L) u v ∧ ¬ Fixes G u := by
  by_cases h : VectorLifting G m k L
  · exact Or.inl (h.short hL)
  · right
    unfold VectorLifting at h
    push Not at h
    exact h

end
end ZilberPink.Coordinates.Tensor.BKUDetector
