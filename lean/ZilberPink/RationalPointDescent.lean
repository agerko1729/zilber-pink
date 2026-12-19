import ZilberPink.RationalPointObstruction
import ZilberPink.LegendreLiouville
import ZilberPink.AALGraph

/-!
# Arithmetic descent of optimal singletons fails when arbitrary fixed factors are allowed
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffinePrincipal AffinePrincipal.Incidence

theorem exists_nonarithmetic_optimal_point :
    ∃ E : EmbeddedSystem, E.d = 1 ∧ E.RationalBase ∧
      ∃ x ∈ E.maximalPoints, x ∈ E.optimalPoints ∧ ¬ Chow.DefinedOverAlgebraics E.B.M.chow {x} := by
  have hw := Legendre.Dilation.transcendental_slope (m:=2) le_rfl
  obtain ⟨E,he,hr,x,hx,ho,ht,_⟩ := exists_embedded_transcendental _ hw 2
  refine ⟨E,he,hr,x,hx,ho,fun hd => ?_⟩
  have hj : E.B.M.rep x (0 : Fin (E.d+1)) ≠ 0 := nonzero E.p x
  obtain ⟨t,ha,_⟩ := hr.stable.exists_algebraicPoint_seq hd (mem_singleton x) hj
  have h₀ : t 0 = x := (ha 0).1
  have hA : E.B.M.AlgebraicPoint x := h₀ ▸ (ha 0).2.2
  let j : Fin E.d := ⟨0,by omega⟩
  have hm : IsAlgebraic ℚ ((back E.p x).val j) := hr.stable.chart_algebraic hA hj j.succ
  exact hw ((ht j) ▸ hm)
end
end ZilberPink.Coordinates
