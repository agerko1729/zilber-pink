import ZilberPink.TensorOrbit

/-!
# Independence of the marking for integral tensor orbits

Copies are transported by integral isometries of the original lattice.
They have the same self-pairing by `Tensor.pair_of_copy`. The Hodge
test for their orbit can be made in any marking at the point.
-/

namespace ZilberPink.Coordinates

open Set

variable {r m k : ℕ} {w : ℤ} {a b : Fin r → ℤ} {B C : Mat r}

/-- A change respecting the splitting intertwines the actions at
each individual parameter. -/
theorem RationalChange.act_torusOperator (e : RationalChange r) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hm : ∀ p, e.l.mulVec '' piece a B p = piece b C p) (z : ℂ) :
    e.act (torusOperator w a B z) = torusOperator w b C z := by
  let s : ℤ → ℂ := fun p => z ^ p * (star z) ^ (w - p)
  have h := (torusOperator_iff w a B hB z _).mp rfl
  apply (torusOperator_iff w b C hC z _).mpr
  simp only [mul_assoc] at h ⊢
  apply (column_action_iff b C _ s).mpr
  intro p v hv
  rw [← hm] at hv
  obtain ⟨u, hu, rfl⟩ := hv
  have hx := (column_action_iff a B _ s).mp h p u hu
  rw [Matrix.mulVec_mulVec, RationalChange.act, mul_assoc, e.vl, mul_one,
    ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul]

namespace Tensor

variable {Q P R : Matrix (Fin r) (Fin r) ℚ} {v u t : Word r m k → ℂ}

theorem Balanced.change (hv : Balanced w a B v) (e : RationalChange r)
    (hB : B.det ≠ 0) (hC : C.det ≠ 0) (hm : ∀ p, e.l.mulVec '' piece a B p = piece b C p) :
    Balanced w b C ((rho m k e.l).mulVec v) := by
  apply (unit_circle_fixed_iff w b hC _).mp
  intro z hz
  have hf := (unit_circle_fixed_iff w a hB v).mpr hv z hz
  rw [Matrix.mulVec_mulVec, ← rho_mul, ← e.act_torusOperator hB hC hm,
    RationalChange.act, mul_assoc, e.vl, mul_one, rho_mul, ← Matrix.mulVec_mulVec, hf]

theorem copy_trans (h : u ∈ copies Q P v) (ht : t ∈ copies P R u) : t ∈ copies Q R v := by
  obtain ⟨e, he, hQ, rfl⟩ := h
  obtain ⟨f, hf, hP, rfl⟩ := ht
  refine ⟨e.comp f, RationalChange.integral_comp he hf, ?_, ?_⟩
  · intro z s
    change pairing Q ((e.l * f.l).mulVec z) ((e.l * f.l).mulVec s) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hQ, hP]
  · change _ = (rho m k (f.v * e.v)).mulVec v
    rw [rho_mul, Matrix.mulVec_mulVec]

theorem copy_symm (h : u ∈ copies Q P v) : v ∈ copies P Q u := by
  obtain ⟨e, he, hQ, rfl⟩ := h
  refine ⟨e.reverse, ⟨he.2, he.1⟩, ?_, ?_⟩
  · intro z s
    change pairing P (e.v.mulVec z) (e.v.mulVec s) = _
    rw [← hQ, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, e.lv,
      Matrix.one_mulVec, Matrix.one_mulVec]
  · change v = (rho m k e.l).mulVec ((rho m k e.v).mulVec v)
    rw [Matrix.mulVec_mulVec, ← rho_mul, e.lv, rho_one, Matrix.one_mulVec]

theorem copies_of_copy (h : u ∈ copies Q P v) (S : Matrix (Fin r) (Fin r) ℚ) :
    copies P S u = copies Q S v :=
  Subset.antisymm (fun _ ht => copy_trans h ht) (fun _ ht => copy_trans (copy_symm h) ht)

end Tensor

namespace Variation

open Tensor

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
variable (V : Variation M r) {i j y : X} {v u : Word r m k → ℂ}

/-- Replacing the reference tensor with any of its copies preserves
the entire locus on the base. -/
theorem orbitLocus_copy (h : u ∈ copies (V.Q i) (V.Q j) v) :
    V.orbitLocus j u = V.orbitLocus i v := by
  simp only [orbitLocus, copies_of_copy h]

theorem mem_orbitLocus_iff (hj : y ∈ V.patch j) :
    y ∈ V.orbitLocus i v ↔
      ∃ u ∈ copies (V.Q i) (V.Q j) v, Balanced V.weight V.label (V.H j y) u := by
  constructor
  · rintro ⟨l, hl, t, ht, hb⟩
    let e := V.transition hl hj
    refine ⟨(rho m k e.v).mulVec t, copy_trans ht ?_, ?_⟩
    · exact ⟨e, V.transition_integral hl hj, V.isometry l j y hl hj, rfl⟩
    · exact hb.change e.reverse (V.polarized l y hl).basis (V.polarized j y hj).basis
        (V.compatibility j l y hj hl)
  · exact fun h => ⟨j, hj, h⟩

end Variation
end ZilberPink.Coordinates
