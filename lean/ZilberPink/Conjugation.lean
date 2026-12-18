import Mathlib.Algebra.MvPolynomial.Monad
import ZilberPink.PointGroup
import ZilberPink.Marking

/-!
# Rational changes of flat marking

Rational equations can be pulled back by conjugating all coordinates.
Minimality then gives the transformation law of the point group.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ}

/-- A change of basis and its inverse, both rational. -/
structure RationalChange (r : ℕ) where
  l : Mat r
  v : Mat r
  lv : l * v = 1
  vl : v * l = 1
  l_rat : ∀ i j, ∃ q : ℚ, (q : ℂ) = l i j
  v_rat : ∀ i j, ∃ q : ℚ, (q : ℂ) = v i j

namespace RationalChange

variable (e : RationalChange r)

def reverse : RationalChange r := ⟨e.v, e.l, e.vl, e.lv, e.v_rat, e.l_rat⟩

noncomputable def act (g : Mat r) : Mat r := e.l * g * e.v

@[simp] theorem reverse_act (g : Mat r) : e.reverse.act (e.act g) = g := by
  change e.v * (e.l * g * e.v) * e.l = g
  rw [← mul_assoc e.v, ← mul_assoc e.v, e.vl, one_mul, mul_assoc, e.vl, mul_one]

@[simp] theorem act_reverse (g : Mat r) : e.act (e.reverse.act g) = g :=
  e.reverse.reverse_act g

@[simp] theorem act_one : e.act 1 = 1 := by simp [act, e.lv]

theorem act_mul (g h : Mat r) : e.act (g * h) = e.act g * e.act h := by
  simp only [act, mul_assoc]
  rw [← mul_assoc e.v e.l, e.vl, one_mul]

theorem det_act (g : Mat r) : (e.act g).det = g.det := by
  rw [act, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, e.lv,
    Matrix.det_one, one_mul]

/-- Substitute rational linear forms in the entries of a matrix. -/
theorem pull_equations :
    ∃ Q : (Fin r × Fin r) → MvPolynomial (Fin r × Fin r) ℚ, ∀ (g : Mat r) ij,
      MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun ij => g ij.1 ij.2) (Q ij) =
        (e.act g) ij.1 ij.2 := by
  classical
  choose L hl using e.l_rat
  choose V hv using e.v_rat
  refine ⟨fun ij => ∑ k, (∑ t, MvPolynomial.C (L ij.1 t) * MvPolynomial.X (t, k)) *
    MvPolynomial.C (V k ij.2), ?_⟩
  intro g ij
  simp [act, Matrix.mul_apply, hl, hv]

theorem rational_preimage {S : Set (Mat r)} (hS : RationalGroup S) :
    RationalGroup (e.act ⁻¹' S) := by
  constructor
  · obtain ⟨F, hF⟩ := hS.equations
    obtain ⟨Q, hQ⟩ := e.pull_equations
    refine ⟨(MvPolynomial.bind₁ Q) '' F, ?_⟩
    ext g
    have he (f : MvPolynomial (Fin r × Fin r) ℚ) :
        MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => g ij.1 ij.2) (MvPolynomial.bind₁ Q f) =
          MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => (e.act g) ij.1 ij.2) f := by
      exact (MvPolynomial.eval₂Hom_bind₁ _ _ _ _).trans (by simp only [hQ]; rfl)
    simp only [Set.mem_preimage, hF, Set.mem_setOf_eq, e.det_act, Set.forall_mem_image, he]
  · change e.act 1 ∈ S
    rw [e.act_one]
    exact hS.one_mem
  · intro g hg h hh
    change e.act (g * h) ∈ S
    rw [e.act_mul]
    exact hS.mul_mem _ hg _ hh
  · intro g hg
    obtain ⟨h, hh, hf, hb⟩ := hS.inverse_mem _ hg
    refine ⟨e.reverse.act h, ?_, ?_, ?_⟩
    · simpa only [Set.mem_preimage, e.act_reverse] using hh
    · simpa only [act_mul, reverse_act, act_one] using congrArg e.reverse.act hf
    · simpa only [act_mul, reverse_act, act_one] using congrArg e.reverse.act hb

variable {w : ℤ} {a b : Fin r → ℤ} {B C : Mat r}

theorem maps_torus (hm : ∀ p, e.l.mulVec '' piece a B p = piece b C p) :
    Set.MapsTo e.act (hodgeTorus w a B) (hodgeTorus w b C) := by
  rintro g ⟨z, hz, he⟩
  refine ⟨z, hz, ?_⟩
  let s : ℤ → ℂ := fun p => z ^ p * (star z) ^ (w - p)
  have hs : ∀ i j, (g * B) i j = B i j * s (a j) :=
    fun i j => (he i j).trans (mul_assoc ..)
  have he' : ∀ i j, (e.act g * C) i j = C i j * s (b j) := by
    apply (column_action_iff b C _ s).mpr
    intro p v hv
    rw [← hm] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    have hx := (column_action_iff a B _ s).mp hs p u hu
    rw [Matrix.mulVec_mulVec, act, mul_assoc, e.vl, mul_one, ← Matrix.mulVec_mulVec,
      hx, Matrix.mulVec_smul]
  exact fun i j => (he' i j).trans (mul_assoc ..).symm

theorem maps_group (hm : ∀ p, e.l.mulVec '' piece a B p = piece b C p) :
    Set.MapsTo e.act (pointGroup w a B) (pointGroup w b C) := by
  intro g hg S hS ht
  exact hg _ (e.rational_preimage hS) (fun _ h => ht (e.maps_torus hm h))

theorem reverse_image {U W : Set (Vec r)} (h : e.l.mulVec '' U = W) :
    e.reverse.l.mulVec '' W = U := by
  subst W
  rw [Set.image_image]
  change (fun u => e.v.mulVec (e.l.mulVec u)) '' U = U
  simp only [Matrix.mulVec_mulVec, e.vl, Matrix.one_mulVec, Set.image_id']

theorem pointGroup_eq (hm : ∀ p, e.l.mulVec '' piece a B p = piece b C p) :
    e.act '' pointGroup w a B = pointGroup w b C := by
  apply Set.Subset.antisymm
  · rintro _ ⟨g, hg, rfl⟩
    exact e.maps_group hm hg
  · intro g hg
    exact ⟨e.reverse.act g,
      e.reverse.maps_group (fun p => e.reverse_image (hm p)) hg, e.act_reverse g⟩

end RationalChange
end ZilberPink.Coordinates
