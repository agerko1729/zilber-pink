import ZilberPink.OGSection
import ZilberPink.OPSubspaces

/-!
# A fixed linear map of all jet spaces preserves the analytic germs
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter Matrix
open scoped Topology

variable {d r h k : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)

theorem truncate_mulVec {f : ℂ → Vec r} (hf : AnalyticAt ℂ f 0) (l : ℕ) :
    truncate l (fun z => A.mulVec (f z)) = copyAction (Fin l) A (truncate l f) := by
  funext p
  change iteratedDeriv p.1.val (fun z => ∑ i, A p.2 i * f z i) 0 / _ =
    ∑ i, A p.2 i * (iteratedDeriv p.1.val (fun z => f z i) 0 / p.1.val.factorial)
  have ha (i) : AnalyticAt ℂ (fun z => A p.2 i * f z i) 0 :=
    analyticAt_const.mul (analyticAt_pi_iff.mp hf i)
  rw [iteratedDeriv_fun_sum (fun i _ => (ha i).contDiffAt), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [iteratedDeriv_const_mul_field, mul_div_assoc]

def Directions (d : ℕ) := {v : Vec d // ∀ i, IsAlgebraic ℚ (v i)}

noncomputable def spaceAt (B : LocalFrame d r h) (v : Directions d) (l : ℕ) :=
  jetSpace l (fun z => B (z • v.val))

variable {B : LocalFrame d r k} {C : LocalFrame d r h}

theorem inclusion_iff_jets
    (hb : ∀ i j, AnalyticAt ℂ (fun x => B x i j) 0)
    (hc : ∀ i j, AnalyticAt ℂ (fun x => C x i j) 0) (hi : LinearIndependent ℂ (C 0).col) :
    (∀ᶠ x in 𝓝 0, (B x).mulVecLin.range.map A.mulVecLin ≤ (C x).mulVecLin.range) ↔
      ∀ v l, (spaceAt B v l).map (copyAction (Fin l) A) ≤ spaceAt C v l := by
  constructor
  · rintro H v l _ ⟨_, ⟨f, hf, hm, rfl⟩, rfl⟩
    have ha : AnalyticAt ℂ (fun z => A.mulVec (f z)) 0 := analyticAt_pi_iff.mpr
      fun i => Finset.analyticAt_fun_sum Finset.univ fun j _ =>
        (show AnalyticAt ℂ (fun _ : ℂ => A i j) 0 from analyticAt_const).mul (analyticAt_pi_iff.mp hf j)
    refine ⟨_, ha, ?_, truncate_mulVec A hf l⟩
    filter_upwards [(along_tendsto v.val).eventually H, hm] with z hz hmem
    exact hz ⟨_, hmem, rfl⟩
  intro H
  have ht (j : Fin k) : ∀ᶠ x in 𝓝 0, A.mulVec ((B x).col j) ∈ (C x).mulVecLin.range := by
    apply (section_iff_jets hc hi (fun i => product_analytic (B := fun _ => A)
      (fun _ _ => analyticAt_const) hb i j)).mpr
    intro v hv l
    let f := fun z : ℂ => (B (z • v)).col j
    have hf : AnalyticAt ℂ f 0 := analyticAt_pi_iff.mpr fun i => along_analytic (hb i j) v
    have hmem : truncate l f ∈ spaceAt B ⟨v, hv⟩ l := by
      refine ⟨_, hf, .of_forall fun z => ?_, rfl⟩
      rw [range_mulVecLin]
      exact Submodule.subset_span (Set.mem_range_self _)
    exact H ⟨v, hv⟩ l ⟨_, hmem, (truncate_mulVec A hf l).symm⟩
  filter_upwards [eventually_all.mpr ht] with x hx
  rw [range_mulVecLin, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
  exact hx j

end ZilberPink.OrbitDescent.Jet
