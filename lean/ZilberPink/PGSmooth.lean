import ZilberPink.PGSpace
import ZilberPink.PGCoordinates
import ZilberPink.SPPower

/-!
# The smooth projective ambient model

On a standard chart the affine coordinates omit the denominator
slot. Inserting one there gives a holomorphic section on the
entire affine space.
-/

noncomputable section

namespace ZilberPink.Coordinates

open Set Filter Topology

namespace Ambient

variable {n : ℕ}

private theorem chart_of_vector (j : Fin n) (v : Vec n) (hv : v j = 1) :
    ∃ x, (model n).rep x j ≠ 0 ∧ (model n).chart j x = v := by
  have hn : v ≠ 0 := fun h => one_ne_zero (hv.symm.trans (congrFun h j))
  obtain ⟨c, hc, he⟩ := rep_ofVector v hn
  have hj : rep (ofVector v hn) j = c := by simp [he, hv]
  refine ⟨ofVector v hn, hj.trans_ne hc, funext fun k => ?_⟩
  change rep (ofVector v hn) k / rep (ofVector v hn) j = v k
  rw [hj, he]
  exact mul_div_cancel_left₀ _ hc

theorem smoothOfDim (n : ℕ) : (model (n + 1)).SmoothOfDim n := by
  let M := model (n + 1)
  intro x
  obtain ⟨j, hj⟩ := Segre.exists_nonzero (M.nonzero x)
  let s : Vec n → Vec (n + 1) := fun v => j.insertNth 1 v
  have h₁ (v) : s v j = 1 := Fin.insertNth_apply_same _ _ _
  have h₂ (v) (i) : s v (j.succAbove i) = v i := Fin.insertNth_apply_succAbove _ _ _ _
  have ha (v : Vec n) : AnalyticAt ℂ s v := by
    apply analyticAt_pi_iff.mpr
    rw [Fin.forall_iff_succAbove j]
    constructor
    · have h : AnalyticAt ℂ (fun _ : Vec n => (1 : ℂ)) v := analyticAt_const
      exact h.congr (.of_forall fun t => (h₁ t).symm)
    · intro i
      have h : AnalyticAt ℂ (fun t : Vec n => t i) v := analyticAt_pi_iff.mp analyticAt_id i
      exact h.congr (.of_forall fun t => (h₂ t i).symm)
  refine ⟨j, hj, j.succAbove, s, ha _,
    .of_forall (fun v => ⟨funext (h₂ v), chart_of_vector j (s v) (h₁ v)⟩),
    j, hj, univ, univ_mem, fun y hy _ => ⟨hy, ?_⟩⟩
  apply funext
  rw [Fin.forall_iff_succAbove j]
  exact ⟨(h₁ _).trans (div_self hy).symm, h₂ _⟩

theorem smooth [IrreducibleSpace (Space n)] (hn : 0 < n) : (model n).Smooth := by
  cases n with
  | zero => exact (Nat.lt_irrefl _ hn).elim
  | succ d => exact (smoothOfDim d).smooth

def obj (n : ℕ) (hn : 0 < n) : ModelObj where
  X := Space n
  irr := irreducible hn
  n := n
  M := model n
  smooth := by letI := irreducible hn; exact smooth hn

end Ambient

namespace ModelObj

variable (S : ModelObj)

theorem positive_ambient : 0 < S.n := by
  obtain ⟨x⟩ := (inferInstance : Nonempty S.X)
  obtain ⟨j, _⟩ := Segre.exists_nonzero (S.M.nonzero x)
  exact Nat.zero_le j.val |>.trans_lt j.isLt

abbrev ambient : ModelObj := Ambient.obj S.n S.positive_ambient

theorem ambient_stable : S.ambient.M.StableOverAlgebraics := Ambient.stable S.n

theorem ambient_projective : S.ambient.M.Projective := Ambient.projective S.n

def intoAmbient (x : S.X) : S.ambient.X := Ambient.ofVector (S.M.rep x) (S.M.nonzero x)

theorem intoAmbient_coordinates : S.M.SameCoordinates S.ambient.M S.intoAmbient :=
  fun x => Ambient.rep_ofVector _ (S.M.nonzero x)

theorem regular_intoAmbient : S.M.RegularInCharts S.ambient.M S.intoAmbient :=
  S.intoAmbient_coordinates.regular

theorem isEmbedding_intoAmbient : IsEmbedding S.intoAmbient :=
  S.intoAmbient_coordinates.isEmbedding

theorem isLocallyClosed_range_intoAmbient : IsLocallyClosed (range S.intoAmbient) :=
  S.intoAmbient_coordinates.isLocallyClosed_range

end ModelObj
end ZilberPink.Coordinates
