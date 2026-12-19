import Mathlib.Order.Filter.Germ.Basic
import ZilberPink.AlgebraicLocalProjective
import ZilberPink.AlgebraicLocalGenerators

/-!
# Local algebraic functions as Zariski germs

Use the Zariski neighborhoods within the subvariety. Irreducibility
makes evaluation on a nonempty open piece faithful on the chart ring.
-/

namespace ZilberPink.Coordinates.ProjectiveModel
open Set Filter ComplexGerms
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    (Y : Subvariety X) {x : X} (hx : x ∈ (Y : Set X)) {j : Fin n} (hj : M.rep x j ≠ 0)
open MvPolynomial

def polynomialGerm (x : X) (j : Fin n) : PrimeChart.Pol n →+* Germ (𝓝[(Y : Set X)] x) ℂ :=
  (Germ.coeRingHom _).comp
    { toFun := fun p y => eval (M.chart j y) p
      map_one' := funext fun y => map_one (eval (M.chart j y))
      map_mul' := fun _ _ => funext fun y => map_mul (eval (M.chart j y)) _ _
      map_zero' := funext fun y => map_zero (eval (M.chart j y))
      map_add' := fun _ _ => funext fun y => map_add (eval (M.chart j y)) _ _ }

include hx hj in
theorem polynomialGerm_eq_zero (p : PrimeChart.Pol n) :
    M.polynomialGerm Y x j p = 0 ↔ p ∈ (M.chartPrime j Y ⟨x,hx,hj⟩).asIdeal := by
  change Germ.ofFun (fun y => eval (M.chart j y) p) = Germ.ofFun (fun _ => 0) ↔ _
  rw [Germ.coe_eq,M.mem_chartPrime]
  constructor
  · intro h y hy hyj
    obtain ⟨U,hU,ho,hxU⟩ := mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
    by_contra hn
    obtain ⟨z,hz,hzU,hz'⟩ := Y.isIrreducible.2 U _ ho (M.isClosed_chart_equation j p).isOpen_compl
      ⟨x,hx,hxU⟩ ⟨y,hy,fun he => hn (he hyj)⟩
    exact hz' fun _ => hU hzU hz
  intro h
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds ((M.isOpen_chartDomain j).mem_nhds hj)]
    with y hy hj
  exact h y hy hj

abbrev chartPoint (hx : x ∈ (Y : Set X)) (hj : M.rep x j ≠ 0) := M.chartPrime j Y ⟨x,hx,hj⟩

theorem mem_chartPoint : M.chart j x ∈ PrimeChart.locus (M.chartPoint Y hx hj) :=
  M.affinePiece_subset j Y _ ⟨x,hx,hj,rfl⟩

def coordGerm : PrimeChart.Coord (M.chartPoint Y hx hj) →+* Germ (𝓝[(Y : Set X)] x) ℂ :=
  Ideal.Quotient.lift _ (M.polynomialGerm Y x j) fun p hp => (M.polynomialGerm_eq_zero Y hx hj p).mpr hp

@[simp] theorem coordGerm_mk (p : PrimeChart.Pol n) :
    M.coordGerm Y hx hj (PrimeChart.coordMap _ p) = M.polynomialGerm Y x j p := rfl

theorem coordGerm_injective : Function.Injective (M.coordGerm Y hx hj) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  obtain ⟨p,rfl⟩ := Ideal.Quotient.mk_surjective b
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((M.polynomialGerm_eq_zero Y hx hj p).mp hb)

def ratioGerm (x : X) (j : Fin n) (p q : PrimeChart.Pol n) : Germ (𝓝[(Y : Set X)] x) ℂ :=
  Germ.ofFun fun y => eval (M.chart j y) p / eval (M.chart j y) q

include hj in
theorem ratioGerm_mul {p q : PrimeChart.Pol n} (hq : eval (M.chart j x) q ≠ 0) :
    M.ratioGerm Y x j p q * M.polynomialGerm Y x j q = M.polynomialGerm Y x j p := by
  apply Germ.coe_eq.mpr
  have h := (M.isClosed_chart_equation j q).isOpen_compl.mem_nhds (x := x) (fun he => hq (he hj))
  filter_upwards [mem_nhdsWithin_of_mem_nhds h] with y hy
  exact div_mul_cancel₀ _ (fun he => hy (fun _ => he))

abbrev chartPointIdeal := PrimeChart.pointIdeal (M.chartPoint Y hx hj) (M.mem_chartPoint Y hx hj)

theorem coordGerm_units (b : (M.chartPointIdeal Y hx hj).primeCompl) : IsUnit (M.coordGerm Y hx hj b.val) := by
  obtain ⟨q,hq⟩ := Ideal.Quotient.mk_surjective b.val
  change PrimeChart.coordMap _ q = b.val at hq
  have hz : eval (M.chart j x) q ≠ 0 := by
    rw [← PrimeChart.character_coordMap _ (M.mem_chartPoint Y hx hj),hq]
    exact b.property
  rw [← hq,coordGerm_mk]
  apply isUnit_iff_exists_inv.mpr
  exact ⟨M.ratioGerm Y x j 1 q,by rw [mul_comm,M.ratioGerm_mul Y hj hz,map_one]⟩

def localGerm : M.localRing Y hx hj →+* Germ (𝓝[(Y : Set X)] x) ℂ :=
  IsLocalization.lift (M.coordGerm_units Y hx hj)

theorem localGerm_map (v : PrimeChart.Coord (M.chartPoint Y hx hj)) :
    M.localGerm Y hx hj (algebraMap _ _ v) = M.coordGerm Y hx hj v :=
  IsLocalization.lift_eq _ v

theorem localGerm_injective : Function.Injective (M.localGerm Y hx hj) := by
  rw [IsLocalization.injective_iff_map_algebraMap_eq (M.chartPointIdeal Y hx hj).primeCompl]
  refine fun b c => ⟨congrArg _,fun h => ?_⟩
  rw [localGerm_map,localGerm_map] at h
  exact congrArg _ (M.coordGerm_injective Y hx hj h)

end
end ZilberPink.Coordinates.ProjectiveModel
