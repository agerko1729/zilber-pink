import Mathlib.RingTheory.Nullstellensatz
import ZilberPink.TRRepresentation

/-!
# Representations regular only on a rational group

A regular function here has a polynomial fraction on a
principal open neighborhood in the group of each point.
The ideal of its global denominators contains a power of
the determinant, so it extends regularly to GL.
-/

namespace ZilberPink.Coordinates

open Set MatrixWords

variable {r s : ℕ} {G : Set (Mat r)} {f : Mat r → ℂ} {φ : Mat r → Mat s}

def GroupRegular (G : Set (Mat r)) (f : Mat r → ℂ) : Prop :=
  ∀ A ∈ G, ∃ p q : Pol r, eval A q ≠ 0 ∧ ∀ B ∈ G, eval B q ≠ 0 → f B = eval B p / eval B q

private def denominators (G : Set (Mat r)) (f : Mat r → ℂ) : Ideal (Pol r) where
  carrier := {q | ∃ p, ∀ B ∈ G, f B * eval B q = eval B p}
  zero_mem' := ⟨0, fun _ _ => by rw [map_zero, mul_zero]⟩
  add_mem' := by
    rintro q u ⟨p, hp⟩ ⟨v, hv⟩
    exact ⟨p + v, fun B hB => by rw [map_add, map_add, mul_add, hp B hB, hv B hB]⟩
  smul_mem' := by
    rintro u q ⟨p, hp⟩
    exact ⟨u * p, fun B hB => by rw [smul_eq_mul, map_mul, map_mul, mul_left_comm, hp B hB]⟩

theorem GroupRegular.exists_det_formula (hf : GroupRegular G f)
    (hG : ∀ A ∈ affine G, A.det ≠ 0 → A ∈ G) :
    ∃ (p q : Pol r) (m : ℕ), (∀ A, eval A q = A.det ^ m) ∧ ∀ A ∈ G, f A * eval A q = eval A p := by
  let D : Matrix (Fin r) (Fin r) (Pol r) := fun i j => MvPolynomial.X (i,j)
  have he (A : Mat r) : eval A D.det = A.det := by
    let e := MvPolynomial.eval (fun ij : Fin r × Fin r => A ij.1 ij.2)
    have hm : e.mapMatrix D = A := by ext i j; simp [e, D]
    exact (e.map_det D).trans (congrArg Matrix.det hm)
  let J := denominators G f
  have hd : D.det ∈ J.radical := by
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) J]
    intro x hx
    let A : Mat r := fun i j => x (i,j)
    have hz (q : Pol r) (hq : q ∈ J) : eval A q = 0 := hx q hq
    change eval A D.det = 0
    rw [he]
    by_contra hn
    have ha : A ∈ G := hG A (fun p hp => hz _ ⟨0, fun B hB => by rw [hp B hB, mul_zero, map_zero]⟩) hn
    obtain ⟨p, q, hq, hp⟩ := hf A ha
    have hh : q * q ∈ J := by
      refine ⟨p * q, fun B hB => ?_⟩
      rw [map_mul, map_mul]
      by_cases hu : eval B q = 0
      · rw [hu, mul_zero, mul_zero, mul_zero]
      · rw [← mul_assoc, hp B hB hu, div_mul_cancel₀ _ hu]
    exact mul_ne_zero hq hq ((map_mul (eval A) q q).symm.trans (hz _ hh))
  obtain ⟨m, p, hp⟩ := Ideal.mem_radical_iff.mp hd
  exact ⟨p, D.det ^ m, m, fun A => by rw [map_pow, he], hp⟩

theorem GroupRegular.exists_extension (hf : GroupRegular G f) (hG : RationalGroup G) :
    ∃ g, FrameRegular g ∧ EqOn g f G := by
  obtain ⟨p, q, m, he, hp⟩ := hf.exists_det_formula (fun _ => hG.mem_of_affine)
  have hne (A : Mat r) (hA : A.det ≠ 0) : eval A q ≠ 0 := by rw [he]; exact pow_ne_zero _ hA
  exact ⟨fun A => eval A p / eval A q, ⟨p, q, fun A hA => ⟨hne A hA, rfl⟩⟩,
    fun A hA => (div_eq_iff (hne A (hG.det_ne hA))).mpr (hp A hA).symm⟩

/-- Regularity and equivariance are both relative to the specified group. -/
structure GroupRegularHom (G : Set (Mat r)) (φ : Mat r → Mat s) : Prop where
  regular : ∀ i j, GroupRegular G (fun A => φ A i j)
  one : φ 1 = 1
  mul : ∀ A ∈ G, ∀ B ∈ G, φ (A * B) = φ A * φ B
  map : ∀ (σ : ℂ ≃+* ℂ) A, A ∈ G → φ (A.map σ) = (φ A).map σ

theorem GroupRegularHom.exists_extension (h : GroupRegularHom G φ) (hG : RationalGroup G) :
    ∃ F, RegularHom G F ∧ EqOn F φ G := by
  choose f hr he using fun i j => (h.regular i j).exists_extension hG
  let F : Mat r → Mat s := fun A i j => f i j A
  have he' (A : Mat r) (hA : A ∈ G) : F A = φ A := by ext i j; exact he i j hA
  refine ⟨F, ⟨hr, ?_, ?_, ?_⟩, fun _ hA => he' _ hA⟩
  · rw [he' _ hG.one_mem, h.one]
  · intro A hA B hB
    rw [he' _ (hG.mul_mem A hA B hB), h.mul A hA B hB, he' A hA, he' B hB]
  · intro σ A hA
    rw [he' _ (hG.map_mem σ hA), h.map σ A hA, he' A hA]

theorem RegularHom.groupRegularHom (h : RegularHom G φ) (hG : RationalGroup G) : GroupRegularHom G φ := by
  refine ⟨fun i j A hA => ?_, h.one, h.mul, h.map⟩
  obtain ⟨p, q, hq⟩ := h.regular i j
  exact ⟨p, q, (hq A (hG.det_ne hA)).1, fun B hB _ => (hq B (hG.det_ne hB)).2⟩

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s}

/-- Around each point the source tori belong to one rational
group, and a homomorphism regular there realizes the target. -/
theorem LocalHodgeRepresentation.of_groups
    (h : ∀ x, ∃ (i j : X) (G : Set (Mat r)) (φ : Mat r → Mat s), RationalGroup G ∧ GroupRegularHom G φ ∧
      M.Near x (fun y => y ∈ V.patch i ∧ y ∈ W.patch j ∧ hodgeTorus V.weight V.label (V.H i y) ⊆ G ∧
        ∀ z : ℂ, z ≠ 0 → φ (torusOperator V.weight V.label (V.H i y) z) =
          torusOperator W.weight W.label (W.H j y) z)) : V.LocalHodgeRepresentation W := by
  intro x
  obtain ⟨i, j, G, φ, hG, hf, hp⟩ := h x
  obtain ⟨F, hF, he⟩ := hf.exists_extension hG
  refine ⟨i, j, F, hp.mono ?_⟩
  rintro y ⟨hi, hj, ht, hz⟩
  exact ChartRepresentation.of_group hi hj hG hF ht fun z hn =>
    (he (ht (torusOperator_mem _ _ _ (V.polarized i y hi).basis hn))).trans (hz z hn)

end Variation
end ZilberPink.Coordinates
