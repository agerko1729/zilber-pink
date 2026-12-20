import ZilberPink.CauchyDual

/-!
# A bounded distribution annihilating the perturbed test operator
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

namespace CauchySystem

open Energy MeasureTheory
variable {Ω ι : Type} [Fintype ι] [TopologicalSpace Ω] {A : PlaneAtlas Ω}

open WeightedPlane
variable [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]

variable (C : Coeff A ι)

structure Current where
  val : Functional A ι
  bound : Bounded val
  zero : ∀ f, val (op C f) = 0

theorem Bounded.shift {S : Functional A ι} (hs : Bounded S) (i : ι) (b : tests A) (x : ℂ) :
    Bounded (component i b + S.comp (coordinate A x)) := by
  obtain ⟨n,c,hc,h⟩ := hs
  obtain ⟨d,hd,he⟩ := component_le i b
  refine ⟨n+1,d+c*(1+‖x‖),by positivity,fun f => ?_⟩
  rw [add_mul,mul_assoc]
  exact (norm_add_le _ _).trans (add_le_add (he (n+1) f)
    ((h _).trans (mul_le_mul_of_nonneg_left (coordinate_le x n f) hc)))

variable {x : Ω} {b : Ω → ℂ} (i : ι) (hb : Selector A b x)

theorem exists_current (hz : ∀ j z, b z * (C i j).val z = 0) :
    ∃ T : Current C, ∀ f (ht : ∀ j, Away A (op C f j).val (A.proj x)),
      T.val (kernelTest C f (A.proj x) ht) =
        pairing ⟨b,hb.test⟩ (kernelTest C f (A.proj x) ht i) + pairing ⟨_,hb.kernel⟩ (f i) := by
  let B : tests A := ⟨b,hb.test⟩
  let K : tests A := ⟨_,hb.kernel⟩
  let Z := coordinate (ι:=ι) A (A.proj x)
  obtain ⟨S,hS,he⟩ := exists_solution C i K
  have h (f) : S (op C f) = pairing K (f i) := LinearMap.congr_fun he f
  let T := component i B + S.comp Z
  have hk : times (coord_field A (A.proj x)) K = diff A plus B := Subtype.ext hb.away.cancel
  have hp (f : Test A ι) : pairing B (op C f i) = pairing B (diff A plus (f i)) := by
    rw [pairing_eq,pairing_eq]
    apply integral_congr_ae
    refine .of_forall fun z => ?_
    change b z * (op C f i).val z = b z * W A plus (f i).val z
    rw [op_apply,mul_sub,Finset.mul_sum]
    simp only [← mul_assoc,hz,zero_mul,Finset.sum_const_zero,sub_zero]

  refine ⟨⟨T,hS.shift i B _,fun f => ?_⟩,fun f ht => ?_⟩
  · change pairing B (op C f i) + S (coordinate A (A.proj x) (op C f)) = 0
    rw [hp,← op_coordinate,h,add_comm]
    change pairing K (times (coord_field A (A.proj x)) (f i)) + _ = 0
    rw [pairing_times,hk]
    exact pairing_parts _ _ _
  change pairing B _ + S (coordinate A _ (kernelTest C f _ ht)) = _
  rw [coordinate_kernel,h]
  rfl

end CauchySystem
end
end ZilberPink.RiemannCover
