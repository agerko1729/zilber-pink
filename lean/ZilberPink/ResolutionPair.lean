import ZilberPink.ResolutionRatio
import ZilberPink.ResolutionFactors

/-!
# Centered product coordinates and inverse charts
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section

abbrev Pair (d : ℕ) := Vec d × ℂ

variable {d : ℕ} {F : Filter (Pair d)} {c : ℂ}

def productChart (h : F ≤ 𝓝 (0,c)) : Chart (d+1) F (0,c) where
  g x := (Fin.tail x,x 0 + c)
  analytic := (analyticAt_pi_iff.mpr (fun i => analyticAt_pi_iff.mp analyticAt_id i.succ)).prod
    ((analyticAt_pi_iff.mp analyticAt_id 0).fun_add analyticAt_const)
  center := Prod.ext rfl (zero_add _)
  lifts := by
    let g := fun x : Pair d => (Fin.cons (x.2 - c) x.1 : Vec (d+1))
    have hg : Continuous g := by fun_prop
    have hg' : g (0,c) = 0 := funext (Fin.cases (sub_self _) (fun _ => rfl))
    exact le_map_of_section (hg' ▸ (hg.tendsto _).mono_left h)
      (Eventually.of_forall fun x => Prod.ext rfl (sub_add_cancel _ _))

def stretch (a : Ex d) (x : Pair d) : Pair d := (x.1,mon a x.1 * x.2)

theorem analytic_stretch (a : Ex d) (x : Pair d) : AnalyticAt ℂ (stretch a) x :=
  analyticAt_fst.prod (((analytic_mon a _).comp analyticAt_fst).fun_mul analyticAt_snd)

def InverseChart (a : Ex d) (F : Filter (Pair d)) (c : ℂ) : Prop :=
  ∃ (C : Chart (d+1) F (0,c)) (v : Vec (d+1) → ℂ),
    (∀ j, Normal (fun t => (C.g t).1 j)) ∧ Normal (fun t => (C.g t).2) ∧
    AnalyticAt ℂ v 0 ∧ v 0 = 0 ∧ ∀ᶠ t in 𝓝 0, mon a (C.g t).1 = (C.g t).2 * v t

theorem inverse_unit {a : Ex d} (ha : a ≠ 0) (hc : c ≠ 0) (h : F ≤ 𝓝 (0,c)) :
    InverseChart a F c := by
  let C := productChart h
  let f := fun t => mon a (C.g t).1
  let g := fun t => (C.g t).2
  have hf : AnalyticAt ℂ f 0 := (analytic_mon a _).comp (analyticAt_fst.comp C.analytic)
  have hg : AnalyticAt ℂ g 0 := analyticAt_snd.comp C.analytic
  have hg' : g 0 ≠ 0 := by simpa [g,C.center] using hc
  refine ⟨C,fun t => f t / g t,fun j => Normal.coordinate j.succ,Normal.unit hg hg',
    hf.fun_div hg hg',by simp [f,C.center,mon_origin a ha],?_⟩
  exact (hg.continuousAt.eventually_ne hg').mono fun _ he => (mul_div_cancel₀ _ he).symm

def blow (i : Fin d) (x : Pair d) : Pair d := (update x.1 i (x.2 * x.1 i),x.2)

theorem inverse_blow (i : Fin d) (b : Ex d) (h : F ≤ map (blow i) (𝓝 (0,0))) :
    InverseChart (Pi.single i 1 + b) F 0 := by
  let B := productChart (le_rfl : 𝓝 ((0,0) : Pair d) ≤ _)
  have ha : AnalyticAt ℂ (blow i) (0,0) := by
    have hy : AnalyticAt ℂ (fun x : Pair d => (x.1,x.2 * x.1 i)) (0,0) :=
      analyticAt_fst.prod (analyticAt_snd.fun_mul (analyticAt_pi_iff.mp analyticAt_fst i))
    exact ((analytic_update i).comp_of_eq hy (by simp)).prod analyticAt_snd
  have h₀ : blow i (0,0) = (0,0) := by simp [blow]
  let C := B.comp (blow i) ha h₀ h
  have hs : Normal (fun t => (C.g t).2) :=
    (Normal.coordinate 0).congr (.of_forall fun t => (add_zero (t 0)).symm)
  have he (t) : (C.g t).1 i = (C.g t).2 * t i.succ := update_self ..
  have hj (j : Fin d) : Normal (fun t => (C.g t).1 j) := by
    by_cases h : j = i
    · subst j
      exact (hs.mul (Normal.coordinate i.succ)).congr (.of_forall fun t => (he t).symm)
    apply (Normal.coordinate j.succ).congr
    exact Eventually.of_forall fun t => by
      change (B.g t).1 j = update (B.g t).1 i ((B.g t).2 * (B.g t).1 i) j
      rw [update_of_ne h]
  refine ⟨C,fun t => t i.succ * mon b (C.g t).1,hj,hs,
    (analyticAt_pi_iff.mp analyticAt_id i.succ).fun_mul
      ((analytic_mon b _).comp (analyticAt_fst.comp C.analytic)),zero_mul _,?_⟩
  exact .of_forall fun t => by rw [mon_add,mon_single,he,mul_assoc]

end
end ZilberPink.ComplexGerms.Resolution
