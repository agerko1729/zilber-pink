import ZilberPink.RealSamplingComplex
import ZilberPink.ReachableRegion
import ZilberPink.AAZImage

/-!
# Equations and strict real inequalities for a regular implicit region
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates MvPolynomial PrimeChart Separation RealSampling
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x y : ℕ → Vec n} {P : ℕ → Finset (JetRing (n+n))}

def positive (P : Finset (JetRing (n+n))) : Set (Vec n) := {y | ∀ p ∈ P, 0 < (eval (pair y) p).re}

theorem continuous_pair : Continuous (pair : Vec n → Vec (n+n)) := by
  apply continuous_pi
  intro i
  induction i using Fin.addCases with
  | left j => simpa only [pair,Fin.append_left] using (continuous_apply j : Continuous (fun w : Vec n => w j))
  | right j => simpa only [pair,Fin.append_right] using (continuous_apply j).comp (continuous_star (R:=Vec n))

theorem isOpen_positive (P : Finset (JetRing (n+n))) : IsOpen (positive P) := by
  apply isOpen_iff_mem_nhds.mpr
  intro w hw
  exact (eventually_all_finset P).mpr fun p hp =>
    (Complex.continuous_re.comp (p.continuous_eval.comp continuous_pair)).continuousAt.eventually (eventually_gt_nhds (hw p hp))

def normTest (p : JetRing n) : JetRing (n+n) :=
  rename (Fin.castAddEmb n) p * rename (Fin.natAddEmb n) (p.map (starRingEnd ℂ))

theorem normTest_eval (w : Vec n) (p : JetRing n) : (eval (pair w) (normTest p)).re = ‖eval w p‖ ^ 2 := by
  have h : pair w ∘ Fin.castAddEmb n = w := funext fun _ => Fin.append_left ..
  have he : pair w ∘ Fin.natAddEmb n = star w := funext fun _ => Fin.append_right ..
  rw [normTest,map_mul,eval_rename,eval_rename,h,he,MaximalSystem.eval_conj,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,
    Complex.sq_norm]

theorem low_normTest (hu : Tendsto u (L : Filter ℕ) atTop) {p : ℕ → JetRing n} (hp : LowHeight L u p) :
    LowHeight L u (fun a => normTest (p a)) :=
  (hp.rename (Fin.castAddEmb n)).mul ((MaximalSystem.low_conj hp).rename (Fin.natAddEmb n)) hu

theorem low_insert (hu : Tendsto u (L : Filter ℕ) atTop) {E : ℕ → Finset (JetRing n)}
    {p : ℕ → JetRing n} (hp : LowHeight L u p) (hE : LowHeightList L u E) :
    LowHeightList L u (fun a => insert (p a) (E a)) := by
  obtain ⟨b,hb,ht⟩ := hp.exists_budget
  obtain ⟨d,hd,he⟩ := hE.exists_budget
  apply lowHeightList_of_tests hu (hb.max hd)
  filter_upwards [ht,he] with a ha he p hp
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact tests_mono _ (le_max_left ..) ha
  exact tests_mono _ (le_max_right ..) (he _ hp)

def regionEquations (s : Finset (Fin n)) (q : PolyField n) : Finset (JetRing (n+n)) :=
  Finset.univ.image (fun i : s => rename (Fin.castAddEmb n) (q i))

theorem region_piece (s : Finset (Fin n)) (q : PolyField n) (P : Finset (JetRing (n+n))) :
    regularRegion s q (positive P) = complexPiece (regionEquations s q) ∅ (insert (normTest (jac q).det) P) := by
  ext w
  have h : pair w ∘ Fin.castAddEmb n = w := funext fun _ => Fin.append_left ..
  have he : (∀ p ∈ regionEquations s q, eval (pair w) p = 0) ↔ ∀ i ∈ s, eval w (q i) = 0 := by
    change pair w ∘ Fin.castAdd n = w at h
    simp [regionEquations,eval_rename,h]
  have hd : 0 < (eval (pair w) (normTest (jac q).det)).re ↔ (atPoint q w).det ≠ 0 := by
    rw [normTest_eval,RingHom.map_det,sq_pos_iff,norm_ne_zero_iff]
    rfl
  simp only [regularRegion,positive,complexPiece,Set.mem_setOf_eq,Finset.forall_mem_insert,he,hd]
  simp only [Finset.notMem_empty,IsEmpty.forall_iff,implies_true,true_and]
  tauto

end
end ZilberPink.Precision.Locus
