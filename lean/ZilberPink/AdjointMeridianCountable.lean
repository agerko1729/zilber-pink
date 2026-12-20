import ZilberPink.AdjointTraceShort

/-! Countably many values on each ordinary loop force a finite orbit of continuous characters. -/

namespace ZilberPink.GroupRigidity

open Set Filter Function Matrix Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open Arithmetic Trace
variable {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [T2Space B] [CompactSpace B]

theorem finite_of_countable {E : Type} [TopologicalSpace E] [T2Space E] (F : B → E) (hF : Continuous F)
    (hc : (range F).Countable) (hm : ∀ a b c, F a = F b → F (a*c) = F (b*c)) : (range F).Finite := by
  letI : Countable (range F) := hc.to_subtype
  let U := fun i : range F => {b | F b = i.val}
  have hU : ⋃ i, U i = univ := eq_univ_of_forall fun t => mem_iUnion.mpr ⟨⟨F t,mem_range_self _⟩,rfl⟩
  obtain ⟨i,z,hz⟩ := nonempty_interior_of_iUnion_of_closed (fun i => isClosed_eq hF continuous_const) hU
  let W := fun t => {b | F b = F t}
  have hW (t : B) : W t ∈ 𝓝 t := by
    have ht : Tendsto (fun b => b*t⁻¹*z) (𝓝 t) (𝓝 z) := by
      simpa using (show Continuous (fun b : B => b*t⁻¹*z) by fun_prop).tendsto t
    have he : F z = i.val := show z ∈ U i from interior_subset hz
    filter_upwards [ht.eventually (mem_interior_iff_mem_nhds.mp hz)] with b hb
    change F b = F t
    simpa [mul_assoc] using hm _ _ (z⁻¹*t) (hb.trans he.symm)
  obtain ⟨L,_,hL⟩ := isCompact_univ.elim_nhds_subcover W fun t _ => hW t
  refine (L.finite_toSet.image F).subset ?_
  rintro _ ⟨b,rfl⟩
  obtain ⟨t,ht,he⟩ := mem_iUnion₂.mp (hL (mem_univ b))
  exact ⟨t,ht,he.symm⟩

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m : ℕ}
    {M : ProjectiveModel X m} (V : Variation M r) (hs : M.Smooth) {x : X}
    (α : B →* MulAut (M.LoopCompletion x))

include hs in
theorem finite_dyadic_of_countable (ha : ∀ b, Continuous (α b)) (hb : ∀ y, Continuous (fun b => α b y))
    (hv : ∀ g : M.Loops x, (range fun b => matrixTrace (V.dyadicPi x) (α b (eta _ g))).Countable) :
    (traceOrbit α (matrixTrace (V.dyadicPi x))).Finite := by
  obtain ⟨S,hS,hg⟩ := M.finite_alphabet hs (M.point x)
  let P := Energy.tests S (2*r^2)
  letI : Finite P := (Energy.finite_tests hS _).to_subtype
  let χ := fun b => matrixTrace (V.dyadicPi x) ∘ α b
  let F := fun (b : B) (g : P) => χ b (eta _ g.val)
  have hi (a b : B) (hab : F a = F b) : χ a = χ b := by
    let ρ := fun b => (V.dyadicPi x).comp ((α b).toMonoidHom.comp (eta (M.Loops x)))
    have hc (b : B) := (V.continuous_matrixTrace x).comp (ha b)
    exact funext (completed_ext (hc a) (hc b) (Energy.trace_eq_of_short (ρ a) (ρ b) hg
      (fun w hw hl => congrFun hab ⟨_,w,hw,hl,rfl⟩)))
  have hc : (range F).Countable := by
    refine (countable_univ_pi fun g : P => hv g.val).mono ?_
    rintro _ ⟨b,rfl⟩ g _
    exact mem_range_self b
  have hF : Continuous F := continuous_pi fun g => (V.continuous_matrixTrace x).comp (hb _)
  have hf : (range F).Finite := finite_of_countable F hF hc fun a b c he => by
    funext g
    simp only [F,χ,Function.comp_apply,map_mul,MulAut.mul_apply]
    exact congrFun (hi a b he) (α c (eta _ g.val))
  apply (V.finite_dyadic_iff_short ha hS hg).mpr
  intro g hg
  refine (hf.image (fun v => v ⟨g,hg⟩)).subset ?_
  rintro _ ⟨b,rfl⟩
  exact ⟨F b,mem_range_self b,rfl⟩

end
end ZilberPink.GroupRigidity
