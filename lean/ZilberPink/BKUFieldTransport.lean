import ZilberPink.BKUFieldFlat
import ZilberPink.BKUFieldLinear

/-!
# Horizontal speeds in the arithmetic locus of a marked column
-/

namespace ZilberPink.Coordinates.FieldTransport

open Function Set Filter
open scoped Topology
noncomputable section

open Specialization Matrix
variable {m n d r : ℕ}

variable {w : Vec n} {A : Vec d → Mat r} {u : Vec r} {C : Chart w d}
    {p : Vec m → Vec d}

def tuple (C : Chart w d) (A : Vec d → Mat r) (u : Vec r) (t : Vec d) : Vec (n+r) :=
  Fin.append (C.g t) ((A t).mulVec u)

def origin (w : Vec n) (A : Vec d → Mat r) (u : Vec r) : Vec (n+r) :=
  Fin.append w ((A 0).mulVec u)

variable (F : Chart (origin w A u) m)

def tailColumn (t : Vec m) := F.g t ∘ Fin.natAdd n

def flat (p : Vec m → Vec d) := inverseColumn (A ∘ p) (tailColumn F)

theorem analytic_tail : AnalyticAt ℂ (tailColumn F) 0 :=
  analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp F.analytic (Fin.natAdd n i)

theorem flat_center (h₀ : p 0 = 0) (hi : (A 0).det ≠ 0) : flat F p 0 = u := by
  have he : tailColumn F 0 = (A 0).mulVec u := by
    ext j
    simp only [tailColumn,Function.comp_apply,F.center,origin,Fin.append_right]
  rw [flat,inverseColumn,Function.comp_apply,h₀,he,mulVec_mulVec,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hi),one_mulVec]

variable (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hi : (A 0).det ≠ 0)
    (hp : AnalyticAt ℂ p 0) (h₀ : p 0 = 0)

include ha hi hp h₀ in
theorem analytic_flat : AnalyticAt ℂ (flat F p) 0 :=
  analytic_inverseColumn (fun i j => (ha i j).comp_of_eq hp h₀) (analytic_tail F)
    (by simpa only [Function.comp_apply,h₀] using hi)

include ha hi hp h₀ in
theorem horizontal_speed (he : C.g ∘ p =ᶠ[𝓝 0] fun t => F.g t ∘ Fin.castAdd r)
    (v : Vec m) (h : fderiv ℂ (flat F p) 0 v = 0) :
    fderiv ℂ (tuple C A u) 0 (fderiv ℂ p 0 v) = fderiv ℂ F.g 0 v := by
  have ht : AnalyticAt ℂ (tuple C A u) 0 := Segre.analyticAt_append C.analytic (CovariantRow.analytic_column ha u)
  let T := tuple C A u ∘ p
  have hT : AnalyticAt ℂ T 0 := ht.comp_of_eq hp h₀
  have htv : fderiv ℂ T 0 v = fderiv ℂ (tuple C A u) 0 (fderiv ℂ p 0 v) := by
    rw [show T = tuple C A u ∘ p from rfl,fderiv_comp 0 (by rw [h₀];exact ht.differentiableAt) hp.differentiableAt,h₀]
    rfl
  rw [←htv]
  ext j
  rw [←show fderiv ℂ (fun t => T t j) 0 v = fderiv ℂ T 0 v j from
    DFunLike.congr_fun (fderiv_apply hT.differentiableAt j) v,
    ←show fderiv ℂ (fun t => F.g t j) 0 v = fderiv ℂ F.g 0 v j from
    DFunLike.congr_fun (fderiv_apply F.analytic.differentiableAt j) v]
  induction j using Fin.addCases
  · rename_i j
    have he' : (fun t => T t (Fin.castAdd r j)) =ᶠ[𝓝 0] fun t => F.g t (Fin.castAdd r j) := by
      filter_upwards [he] with t h
      simpa only [T,Function.comp_apply,tuple,Fin.append_left] using congrFun h j
    rw [he'.fderiv_eq]
  rename_i j
  have hu : ∀ i j, AnalyticAt ℂ (fun t => (A ∘ p) t i j) 0 := fun i j => (ha i j).comp_of_eq hp h₀
  have hh := speed_of_flat hu (analytic_tail F) (show ((A ∘ p) 0).det ≠ 0 by rwa [Function.comp_apply,h₀]) v h
  rw [show inverseColumn (A ∘ p) (tailColumn F) 0 = u from flat_center F h₀ hi] at hh
  simp only [T,Function.comp_apply,tuple,Fin.append_right]
  change fderiv ℂ (fun t => CovariantRow.column (A ∘ p) u t j) 0 v = fderiv ℂ (fun t => tailColumn F t j) 0 v
  rw [fderiv_apply (CovariantRow.analytic_column hu u).differentiableAt,
    fderiv_apply (analytic_tail F).differentiableAt]
  exact congrFun hh.symm j

end
end ZilberPink.Coordinates.FieldTransport
