import ZilberPink.HeckeExcessRecover
import ZilberPink.HeckeExcessFamily

/-!
# Rational pair rigidity along analytic families of initial conditions
-/

namespace ZilberPink.Legendre.HeckeExcess

open Function Set Filter Coordinates UpperCharts DisjointCusp PlaneGraph
open scoped Topology
noncomputable section
variable {d k : ℕ}

def motion (P : Fin k → Patch) (u : Seed k) (i : Fin k) : Mat 2 :=
  legendreFrame (P i).sol (u.y i) * ((u.B i)⁻¹ * u.A i)

theorem motion_state (P : Fin k → Patch) (G : Family k) (i : Fin k) :
    motion P (state G 0) i = operator (P i) (G i) * PlaneGraph.frame (G i).x (G i).x := by
  simp [motion,operator,mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_frame (G i).hx))]

def ratio (P : Fin k → Patch) (u : Seed k) (i j : Fin k) : Mat 2 := motion P u j * (motion P u i)⁻¹

theorem ratio_state (P : Fin k → Patch) {G : Family k} (h : Together G) (i j : Fin k) :
    ratio P (state G 0) i j = operator (P j) (G j) * (operator (P i) (G i))⁻¹ := by
  rw [ratio,motion_state,motion_state,Matrix.mul_inv_rev,h j i,mul_assoc,
    ← mul_assoc (PlaneGraph.frame _ _),Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (det_frame (G i).hx)),one_mul]

def Entries (F : Vec d → Mat 2) : Prop := ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0

variable {F H : Vec d → Mat 2}

theorem Entries.det (h : Entries F) : AnalyticAt ℂ (fun t => (F t).det) 0 := by
  simp only [Matrix.det_fin_two]
  exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))

theorem Entries.mul (h : Entries F) (g : Entries H) : Entries (fun t => F t * H t) :=
  fun i j => Finset.analyticAt_fun_sum Finset.univ fun l _ => (h i l).mul (g l j)

theorem Entries.inv (h : Entries F) (hd : (F 0).det ≠ 0) : Entries (fun t => (F t)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv]
  apply (h.det.inv hd).mul
  simp only [Matrix.adjugate_fin_two]
  fin_cases i <;> fin_cases j
  · exact h _ _
  · exact (h _ _).neg
  · exact (h _ _).neg
  · exact h _ _

variable {u : Vec d → Seed k}

theorem good_near (ha : ∀ i, AnalyticAt ℂ (fun t => u t i) 0) (h : Seed.Good (u 0)) :
    ∀ᶠ t in 𝓝 0, Seed.Good (u t) := by
  apply eventually_all.mpr
  intro i
  have hA : Entries (fun t => (u t).A i) := fun a b => ha (i,.inr (.inl (a,b)))
  have hB : Entries (fun t => (u t).B i) := fun a b => ha (i,.inr (.inr (a,b)))
  exact ((ha (i,.inl 0)).continuousAt.eventually (twice.finite_toSet.isClosed.isOpen_compl.mem_nhds (h i).1)).and
    ((hA.det.continuousAt.eventually_ne (h i).2.1).and (hB.det.continuousAt.eventually_ne (h i).2.2))

theorem motion_entries (P : Fin k → Patch) (ha : ∀ i, AnalyticAt ℂ (fun t => u t i) 0)
    (h : Seed.Good (u 0)) (hv : ∀ i, (u 0).y i ∈ (P i).region) (i : Fin k) :
    Entries (fun t => motion P (u t) i) ∧ (motion P (u 0) i).det ≠ 0 := by
  have hA : Entries (fun t => (u t).A i) := fun a b => ha (i,.inr (.inl (a,b)))
  have hB : Entries (fun t => (u t).B i) := fun a b => ha (i,.inr (.inr (a,b)))
  have hw : Entries (fun t => legendreFrame (P i).sol ((u t).y i)) := fun a b =>
    (analytic_legendreFrame ((P i).analytic_solution (hv i)) a b).comp (f:=fun t => (u t).y i) (x:=0) (ha (i,.inl 1))
  refine ⟨hw.mul ((hB.inv (h i).2.2).mul hA),?_⟩
  rw [motion,Matrix.det_mul,Matrix.det_mul]
  exact mul_ne_zero ((P i).independent (hv i)) (mul_ne_zero (inv_det (h i).2.2) (h i).2.1)

theorem rational_marking {i j : Patch} {z : ℂ} (hi : z ∈ i.region) (hj : z ∈ j.region) :
    ∃ e : RationalChange 2, ∀ᶠ t in 𝓝 z, Matches e.l (j.value t) (i.value t) := by
  let A := Patch.transition i j z
  let f := Int.castRingHom ℂ
  let V := (A : Patch.ZMat).map f
  let W := (A⁻¹ : Patch.G).val.map f
  have he : V*W = 1 := by
    unfold V W
    rw [← Matrix.map_mul,← Matrix.SpecialLinearGroup.coe_mul,mul_inv_cancel]
    simp
  let e : RationalChange 2 := ⟨V,W,he,mul_eq_one_comm.mp he,
    fun i j => ⟨(A:Patch.ZMat) i j,by simp [V,f]⟩,fun i j => ⟨(A⁻¹ : Patch.G).val i j,by simp [W,f]⟩⟩
  refine ⟨e,?_⟩
  filter_upwards [i.isOpen.mem_nhds hi,j.isOpen.mem_nhds hj,Patch.near_transition hi hj] with t hu hv ht
  have h := Patch.mobius hu hv
  rw [ht] at h
  exact h

theorem match_of_ratio {G : Family k} {P : Fin k → Patch} (h : Together G)
    (hv : ∀ i, (G i).y 0 ∈ (P i).region) {i j : Fin k} {e : RationalChange 2} {b : ℂ}
    (hb : b ≠ 0) (he : ratio P (state G 0) i j = b • e.l) : PeriodMatch ((G i).y 0) ((G j).y 0) := by
  have hh := (operator_matches (hv j)).self_of_nhds
  rw [h j i] at hh
  have ht := hh.compose (operator_matches (hv i)).self_of_nhds.inverse
  rw [←ratio_state P h,he] at ht
  obtain ⟨a,ha⟩ := rational_marking (hv i) (mem_pick (G i).hy)
  obtain ⟨c,hc⟩ := rational_marking (mem_pick (G j).hy) (hv j)
  exact ⟨c.comp (e.comp a),hc.self_of_nhds.compose ((ht.unscaled hb).compose ha.self_of_nhds)⟩

end
end ZilberPink.Legendre.HeckeExcess
