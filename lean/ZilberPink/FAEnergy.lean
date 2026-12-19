import ZilberPink.FAProjector

/-!
# Polarized energy of an orthogonal projection

The change of energy splits into a real part of a linear
functional and two quadratic terms.
-/

namespace ZilberPink.Coordinates.FixedPart

open Matrix SplitAnalytic FiniteMonodromy

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {B C : Mat r}
    {Q : Matrix (Fin r) (Fin r) ℚ} {u v : Vec r}

noncomputable def cross (w p : ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (v : Vec r) : Vec r →ₗ[ℂ] ℂ where
  toFun u := Complex.I ^ (2 * p - w) * pairing Q u (star v) +
    star (Complex.I ^ (2 * p - w) * pairing Q v (star u))
  map_add' x y := by
    simp only [pairing_eq_dotProduct, star_add, mulVec_add, add_dotProduct, dotProduct_add, mul_add]
    abel
  map_smul' c x := by
    simp only [pairing_eq_dotProduct, star_smul, mulVec_smul, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, star_mul', star_star, RingHom.id_apply]
    ring

theorem energy_sub (w p : ℤ) (Q : Matrix (Fin r) (Fin r) ℚ) (u v : Vec r) :
    energy w p Q (u - v) = energy w p Q u + energy w p Q v - (cross w p Q v u).re := by
  simp only [cross, LinearMap.coe_mk, AddHom.coe_mk, energy, star_sub, pairing_eq_dotProduct,
    mulVec_sub, sub_dotProduct, dotProduct_sub, mul_sub, Complex.sub_re, Complex.add_re,
    Complex.star_def, Complex.conj_re]
  abel

theorem projection_energy (hB : Polarized w a Q B) (v : Vec r) (hu : u ∈ step a B p) :
    energy w p Q ((projector a B p).mulVec v) = (cross w p Q v u).re - energy w p Q u +
      energy w p Q (u - (projector a B p).mulVec v) := by
  let x := (projector a B p).mulVec v
  have ho := opposite_orthogonal hB hu (projection_residual hB.basis a p v)
  simp only [pairing_eq_dotProduct, star_sub, mulVec_sub, sub_dotProduct, dotProduct_sub,
    sub_eq_zero] at ho
  simp only [← pairing_eq_dotProduct] at ho
  have he : cross w p Q v u = cross w p Q x u := by
    simp only [cross, LinearMap.coe_mk, AddHom.coe_mk, x, ho.1, ho.2]
  rw [he, energy_sub]
  abel

theorem energy_change (hB : Polarized w a Q B) (hC : Polarized w a Q C) (v : Vec r)
    {u k : Vec r} (hu : u ∈ step a C p) (hk : k ∈ step a C (w + 1 - p))
    (hl : u - (projector a B p).mulVec v ∈ columnSpace B {i | a i < p}) :
    let x := (projector a B p).mulVec v
    let y := (projector a B (w + 1 - p)).mulVec (star v)
    energy w p Q ((projector a C p).mulVec v) - energy w p Q x =
      (cross w p Q v (u - x)).re - energy w p Q (u - x) +
      energy w p Q ((projector a C p).mulVec (u - x + star (k - y))) := by
  dsimp only
  let x := (projector a B p).mulVec v
  let y := (projector a B (w + 1 - p)).mulVec (star v)
  have hx : x ∈ step a B p := projection_mem ..
  have hxy : x + star y = v := projection_complement hB p v
  have ho := opposite_orthogonal hB hx hl
  have he : cross w p Q x (u - x) = 0 := by
    simp only [cross, LinearMap.coe_mk, AddHom.coe_mk, x, ho.1, ho.2, mul_zero, star_zero, add_zero]
  have hx' := energy_sub w p Q x x
  rw [sub_self, energy_zero] at hx'
  have hu' := energy_sub w p Q u x
  rw [map_sub, sub_eq_zero] at he
  rw [he] at hu'
  have hproj : (projector a C p).mulVec (u - x + star (k - y)) = u - (projector a C p).mulVec v := by
    rw [star_sub, sub_add_sub_comm, hxy, mulVec_sub, mulVec_add, projector_fixes a C hC.basis p hu,
      projector_kills a C hC p hk, add_zero]
  have hb := projection_energy hB v hx
  have hc := projection_energy hC v hu
  rw [show (projector a B p).mulVec v = x from rfl, sub_self, energy_zero] at hb
  rw [hproj, map_sub, Complex.sub_re]
  change energy w p Q ((projector a C p).mulVec v) - energy w p Q x =
    (cross w p Q v u).re - (cross w p Q v x).re - energy w p Q (u - x) + _
  linarith only [hb, hc, hx', hu']

end ZilberPink.Coordinates.FixedPart
