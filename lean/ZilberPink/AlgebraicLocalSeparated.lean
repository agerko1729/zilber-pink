import ZilberPink.AlgebraicLocalGenerators
import ZilberPink.SimpleFiber

/-!
# A separating coordinate has a simple local equation

Divide its minimal polynomial by the known linear factor over the
coordinate ring. A root in the second factor would persist under
specialization and lift near the same point, contrary to injectivity
and generic separability.
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial
noncomputable section

variable {n : ℕ}

open Set Filter
open scoped Topology
variable (P : Spec n)

def readTuple {d : ℕ} (g : Fin d → Coord P) (y : Vec n) : Vec d :=
  fun i => readCoord P (g i) y

theorem analytic_readTuple {d : ℕ} (g : Fin d → Coord P) (y : Vec n) :
    AnalyticAt ℂ (readTuple P g) y :=
  analyticAt_pi_iff.mpr fun i => analytic_readCoord P (g i) y

theorem readCoord_coords (g : Coord P →ₐ[ℂ] ℂ) (v : Coord P) :
    readCoord P v (g ∘ coords P) = g v := by
  rw [readCoord,eval_coordMap,coordMap_liftCoord]

variable (d : ℕ) [Algebra (Pol d) (Coord P)]

def normCoords : Fin d → Coord P := fun i => algebraMap (Pol d) (Coord P) (X i)

theorem Above.readTuple {g : Coord P →ₐ[ℂ] ℂ} {t : Vec d} (hg : Above g t) :
    readTuple P (normCoords P d) (g ∘ coords P) = t := by
  funext i
  rw [PrimeChart.readTuple,readCoord_coords,normCoords,hg,eval_X]

variable [IsScalarTower ℂ (Pol d) (Coord P)]

theorem above_character {x : Vec n} (hx : x ∈ locus P) :
    Above (character P hx) (readTuple P (normCoords P d) x) := by
  obtain ⟨t,ht⟩ := exists_above (d := d) (character P hx)
  have he : character P hx ∘ coords P = x := funext (character_coords P hx)
  rwa [← ht.readTuple P d,he] at ht

variable [FaithfulSMul (Pol d) (Coord P)] [Algebra.IsIntegral (Pol d) (Coord P)]

omit [IsScalarTower ℂ (Pol d) (Coord P)] in
private theorem linear_factor (b : Coord P) : ∃ q : Polynomial (Coord P),
    q.Monic ∧ q.eval b ≠ 0 ∧
    (minpoly (Pol d) b).map (algebraMap (Pol d) (Coord P)) = (Polynomial.X - Polynomial.C b) * q := by
  let f := minpoly (Pol d) b
  have hi := Algebra.IsIntegral.isIntegral (R := Pol d) b
  have hr : (f.map (algebraMap (Pol d) (Coord P))).IsRoot b := by
    rw [Polynomial.IsRoot,← Polynomial.eval₂_eq_eval_map]
    exact minpoly.aeval _ _
  obtain ⟨q,hq⟩ := Polynomial.dvd_iff_isRoot.mpr hr
  refine ⟨q,(Polynomial.monic_X_sub_C b).of_mul_monic_left (hq ▸ (minpoly.monic hi).map _),?_,hq⟩
  intro hz
  have he : Polynomial.aeval b f.derivative = 0 := by
    rw [Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map,← Polynomial.derivative_map,hq,
      Polynomial.derivative_mul]
    simp [hz]
  have hd : f ∣ f.derivative := minpoly.isIntegrallyClosed_dvd hi he
  have h := Polynomial.eq_zero_of_dvd_of_degree_lt hd (Polynomial.degree_derivative_lt (minpoly.monic hi).ne_zero)
  exact (minpoly.natDegree_pos hi).ne' (Polynomial.natDegree_eq_zero_of_derivative_eq_zero h)

def Separates (x : Vec n) (p : Pol n) : Prop :=
  ∀ y, (∀ i, (minpoly (Pol d) (coords P i)).eval₂
    (eval (readTuple P (normCoords P d) x)) (y i) = 0) → eval y p = eval x p → y = x

theorem simple_at_of_separates {x : Vec n} (hx : x ∈ locus P) {U : Set (Vec n)} (hU : U ∈ 𝓝 x)
    (hi : InjOn (readTuple P (normCoords P d)) (locus P ∩ U)) {p : Pol n} (hp : Separates P d x p) :
    ∃ q : Polynomial (Coord P), q.eval (coordMap P p) ∉ pointIdeal P hx ∧
    (minpoly (Pol d) (coordMap P p)).map (algebraMap (Pol d) (Coord P)) =
      (Polynomial.X - Polynomial.C (coordMap P p)) * q := by
  let b := coordMap P p
  obtain ⟨q,hq,hn,he⟩ := linear_factor P d b
  refine ⟨q,?_,he⟩
  intro hz
  let H := fun y : locus P => (character P y.property).toRingHom
  let a : locus P := ⟨x,hx⟩
  have ha (v : Coord P) : ContinuousAt (fun y => H y v) a := by
    have hh : (fun y => H y v) = (readCoord P v) ∘ Subtype.val :=
      funext fun y => (readCoord_eq P y.property v).symm
    rw [hh]
    exact (analytic_readCoord P v x).continuousAt.comp continuous_subtype_val.continuousAt
  have hroot : q.eval₂ (H a) (eval x p) = 0 := by
    rw [← character_coordMap P hx]
    exact (Polynomial.eval₂_at_apply (H a) b).trans hz
  let f := fun i => minpoly (Pol d) (coords P i)
  have hm (i) : (f i).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  obtain ⟨V,hV,ht⟩ := roots_near_tuple hm hp hU
  have hnear := Specialization.nearby_root ha q (by simp [hq.leadingCoeff]) hroot hV
  let t := readTuple P (normCoords P d)
  have ht' : Tendsto (fun y : locus P => t y.val) (𝓝 a) (𝓝 (t x)) :=
    (analytic_readTuple _ _ x).continuousAt.tendsto.comp (continuous_subtype_val.tendsto a)
  have hevent : ∀ᶠ y : locus P in 𝓝 a, H y (q.eval b) = 0 := by
    filter_upwards [hnear,ht'.eventually ht,(continuous_subtype_val.tendsto a).eventually hU]
      with y hy hty hyU
    obtain ⟨z,hz,hz'⟩ := hy.2
    have hh : (H y).comp (algebraMap (Pol d) (Coord P)) = eval (t y.val) :=
      RingHom.ext (above_character P d y.property)
    have heq : (minpoly (Pol d) b).eval₂ (eval (t y.val)) z = 0 := by
      rw [← hh,← Polynomial.eval₂_map,he,Polynomial.eval₂_mul,hz',mul_zero]
    obtain ⟨g,hg,hval⟩ := lift_root b (t y.val) z heq
    change Above g (t y.val) at hg
    have hgp : eval (g ∘ coords P) p = z := (eval_coordMap P g p).trans hval
    have hgU := hty _ (fun i => hg.root (coords P i)) (hgp.symm ▸ hz)
    have hgy : g ∘ coords P = y.val :=
      hi ⟨mem_locus_coords P g,hgU⟩ ⟨y.property,hyU⟩ (hg.readTuple P d)
    have hzy : H y b = z := (character_coordMap P y.property p).trans (hgy ▸ hgp)
    rwa [← hzy,Polynomial.eval₂_at_apply] at hz'
  rw [nhds_subtype,eventually_comap] at hevent
  have hv : liftCoord P (q.eval b) ∉ P.asIdeal := by
    intro h
    apply hn
    rw [← coordMap_liftCoord P (q.eval b)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  obtain ⟨y,⟨hy,hneq⟩,hy'⟩ := ((frequently_mem_locus_ne P hx hv).and_eventually hevent).exists
  exact hneq ((readCoord_eq P hy _).trans (hy' ⟨y,hy⟩ rfl))

end
end ZilberPink.PrimeChart
