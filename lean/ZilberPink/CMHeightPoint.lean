import ZilberPink.AAQPrime
import ZilberPink.AAOSeparated
import ZilberPink.PointSheetComponent
import ZilberPink.PointSheetCost

/-!
# Arithmetic cost of isolated points of a bounded chart cut

The coefficient fields of the equations can differ. At a singleton
component the implicit low system has no free coordinates. The
relative lifting estimate therefore bounds the cost of the point
itself, without an approximation step.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Precision MvPolynomial
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
  {L : Ultrafilter ℕ} {u k : ℕ → ℕ} {x : ℕ → X} {j : Fin n}

private theorem independent_of_zero {d : ℕ} (hd : d = 0) {g : ℝ} (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (t : ℕ → Vec d) : IndependentResidue L u g t := by
  subst d
  exact independentResidue_empty hu t

theorem StableOverAlgebraics.subpower_cost_of_point_chartBounded (hM : M.StableOverAlgebraics)
    (hu : Tendsto u (L : Filter ℕ) atTop) (hk : Subpower L k u)
    (hx : ∀ᶠ a in (L : Filter ℕ), M.pointsOf x a ∈ M.chartBounded (k a))
    (hj : ∀ᶠ a in (L : Filter ℕ), M.rep (x a) j ≠ 0) :
    ∃ b : ℕ → ℕ, Subpower L b u ∧ ∀ᶠ a in (L : Filter ℕ), Locus.ArithmeticCost (M.chart j (x a)) (b a) (b a) := by
  classical
  let Z := M.pointsOf x
  let z := M.chart j ∘ x
  let E := fun a => M.chartRelations (Z a) j ((k a+1)^2)
  have hE : LowHeightList L u E := lowHeightList_of_tests hu ((hk.add hu (subpower_const hu 1)).pow 2)
    (.of_forall fun a p hp => (M.mem_chartRelations.mp hp).1)
  have hm : ∀ᶠ a in (L : Filter ℕ), Z a ∈ maximalMembers (inside (M.chartCut j (E a))) := by
    filter_upwards [hx,hj] with a hx hj
    exact M.component_chartRelations hx (mem_singleton _) hj
  have hh : M.AvoidsTests L u j Z x := by
    refine ⟨hj.mono fun a ha => ⟨mem_singleton _,ha⟩,.of_forall fun a p _ he => ?_⟩
    exact (M.mem_chartIdeal _ _ _).mpr fun y hy _ => by rw [show y = x a from hy,he]
  obtain ⟨N⟩ := Locus.exists_maximalSystem hu z
  have hl : ∀ᶠ a in (L : Filter ℕ), ∀ i, MvPolynomial.X i - C (z a i) ∈ (N.prime a).asIdeal := by
    filter_upwards [hh.prime_eq N hu hM hE hm] with a ha i
    rw [ha,M.mem_chartIdeal]
    intro y hy _
    simp [show y = x a from hy,z]
  obtain ⟨p,hp,_⟩ := N.exists_low_projection hu
  have hd : Locus.dimension N.s = 0 := by
    by_contra hd
    let i : Fin (Locus.dimension N.s) := ⟨0,Nat.pos_of_ne_zero hd⟩
    obtain ⟨a,h,h'⟩ := (hp.and hl).exists
    let P := MvPolynomial.X i - C (z a (p i))
    have hP : P ∈ (PrimeSpectrum.comap (rename p).toRingHom (N.prime a)).asIdeal := by
      change rename p P ∈ (N.prime a).asIdeal
      simpa only [P,map_sub,rename_X,rename_C] using h' (p i)
    rw [h,Ideal.mem_bot] at hP
    have he := congrArg (eval (fun _ => z a (p i) + 1)) hP
    simp [P] at he
  obtain ⟨y,c,hy,hb⟩ := N.exists_separated_lift hu
  have hc : ∀ i, Moderate L u c (fun a => z a i) := by
    intro i
    apply moderate_of_exp hu le_rfl
    filter_upwards [hl,hy,hb _ (lowHeight_X hu i)] with a ha hy hb
    have he : y a i = z a i := sub_eq_zero.mp (by simpa using hy _ (ha i))
    simpa only [eval_X,he] using hb.1
  have hg : 0 ≤ (c:ℝ) ∧ Tendsto u (L : Filter ℕ) atTop := ⟨Nat.cast_nonneg c,hu⟩
  have he := independent_of_zero hd hg (fun a => z a ∘ p)
  obtain ⟨b,hb,hcost⟩ := N.exists_relativeLift hg hc he (lt_add_one (c:ℝ))
  let d := Module.finrank ℚ Gaussian.field
  refine ⟨fun a => max (d*b a) (b a),((subpower_const hu d).mul hb).max hb,?_⟩
  have hempty (i : Fin (Locus.dimension N.s)) : False := by have := i.isLt; omega
  filter_upwards [hcost] with a ha
  obtain ⟨J,hJ,hE,hm,hr,h⟩ := ha Gaussian.field (z a) (N.chart a).center_mem
    (Metric.mem_ball_self (Real.exp_pos _)) (fun i => (hempty i).elim)
  refine ⟨J,hJ,hE,hm,hr.trans (le_max_left _ _),fun F hF hf v hv i => ?_⟩
  letI := hF
  have he := h F hf v hv 0 (fun i => (hempty i).elim) i
  simp only [add_zero,mul_one] at he
  exact he.mono (le_max_right _ _)

end
end ZilberPink.Coordinates.ProjectiveModel
