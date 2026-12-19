import ZilberPink.ParameterRootSpace
import ZilberPink.ParameterGraphRoot

/-!
# Analytic sheets near any tuple of roots
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

open PathCover Topology
namespace System
variable {P : Finset ℂ} {n : ℕ} (S : System P n)

theorem cont : Continuous S.proj := continuous_fst.comp continuous_subtype_val
theorem cont_coords : Continuous S.coords := continuous_snd.comp continuous_subtype_val

theorem local_graph (b : S.graph) :
    ∃ g : ℂ → Fin n → ℂ, AnalyticAt ℂ g (S.proj b).val ∧ g (S.proj b).val = S.coords b ∧
      ∀ᶠ v in 𝓝 b.val, v ∈ S.graph ↔ v.2 = g v.1.val := by
  let x := S.proj b
  have h (i : Fin n) := exists_graph_root (S.good x i).2
    ((S.mem_roots x i (S.coords b i)).mp (b.property i))
  choose f hf he h using h
  refine ⟨fun t i => f i t,analyticAt_pi_iff.mpr hf,funext he,?_⟩
  have hh (i : Fin n) : Continuous (fun t : punctured P × (Fin n → ℂ) => (t.1.val,t.2 i)) := by fun_prop
  filter_upwards [eventually_all.mpr (fun i => ((hh i).tendsto b.val).eventually (h i))] with v hv
  exact ⟨fun k => funext fun i => (hv i).mp ((S.mem_roots v.1 i _).mp (k i)),
    fun k i => (S.mem_roots v.1 i _).mpr ((hv i).mpr (congrFun k i))⟩

theorem analytic_coords (b : S.graph) :
    ∃ g : ℂ → Fin n → ℂ, AnalyticAt ℂ g (S.proj b).val ∧
      ∀ᶠ v in 𝓝 b, S.coords v = g (S.proj v).val := by
  obtain ⟨g,h,_,k⟩ := S.local_graph b
  exact ⟨g,h,((continuous_subtype_val.tendsto b).eventually k).mono fun v hv => hv.mp v.property⟩

theorem open_map : IsOpenMap S.proj := by
  intro A hA
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨b,hb,rfl⟩
  obtain ⟨U,ho,he⟩ := isOpen_induced_iff.mp hA
  obtain ⟨g,h,hg,k⟩ := S.local_graph b
  let f := fun y : punctured P => (y,g y.val)
  have hf : ContinuousAt f (S.proj b) :=
    continuousAt_id.prodMk (h.continuousAt.comp continuous_subtype_val.continuousAt)
  have heq : f (S.proj b) = b.val := Prod.ext rfl hg
  have hU : b.val ∈ U := by rwa [← he] at hb
  have ht := hf.tendsto
  rw [heq] at ht
  filter_upwards [ht.eventually k,ht.eventually (ho.eventually_mem hU)] with y hy hyU
  exact ⟨⟨f y,hy.mpr rfl⟩,he ▸ hyU,rfl⟩

theorem local_homeomorph : IsLocalHomeomorph S.proj := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro b
  obtain ⟨g,_,hg⟩ := S.analytic_coords b
  obtain ⟨A,hA,ho,hb⟩ := mem_nhds_iff.mp hg
  refine ⟨A,ho.mem_nhds hb,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨S.cont.comp continuous_subtype_val,?_,S.open_map.comp ho.isOpenMap_subtype_val⟩⟩
  intro u v he
  exact Subtype.ext (Subtype.ext (Prod.ext he
    ((hA u.property).trans ((congrArg (g ∘ Subtype.val) he).trans (hA v.property).symm))))

end System
end Equation
end
end ZilberPink.Energy.Characters
