import ZilberPink.FirstMonodromyLocal
import ZilberPink.TupleSpecialization

/-!
# Ordinary disks for testing an inhomogeneous equation
-/

namespace ZilberPink.Fuchsian.Infinitesimal.TraceEvidence

open Filter Function Set Metric PathCover Coordinates DiskFlow Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F U : ℂ → Mat r}

theorem algebraic_mem {D : Set ℂ} (hD : IsOpen D) (hn : D.Nonempty) :
    ∃ x ∈ D, IsAlgebraic ℚ x := by
  obtain ⟨z,hz⟩ := hn
  let t : Vec 1 := fun _ => z
  have hm : {w : Vec 1 | w 0 ∈ D} ∈ 𝓝 t :=
    (continuous_apply (0:Fin 1)).continuousAt.preimage_mem_nhds (hD.mem_nhds hz)
  obtain ⟨u,hu,h,_⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense t) _ hm
  exact ⟨u 0,hu,h 0⟩

structure Cell (P : Finset ℂ) (A : ℂ → Mat r) where
  center : ℂ
  radius : ℝ
  a : ℂ
  mem : a ∈ ball center radius
  alg : IsAlgebraic ℚ a
  avoids : ball center radius ⊆ punctured P
  U : ℂ → Mat r
  fund : ∀ t ∈ ball center radius, Fundamental A U t

namespace Cell

abbrev disk (C : Cell P A) := ball C.center C.radius

theorem exists_through (ha : AnalyticOnNhd ℂ A (punctured P)) {z : ℂ} (hz : z ∉ P) :
    ∃ C : Cell P A, z ∈ C.disk := by
  obtain ⟨U,_,hu⟩ := exists_fundamental (ha z hz)
  obtain ⟨R,hR,hs⟩ := Metric.mem_nhds_iff.mp (((isOpen_punctured P).eventually_mem hz).and hu)
  obtain ⟨a,h,he⟩ := algebraic_mem isOpen_ball ⟨z,mem_ball_self hR⟩
  exact ⟨⟨z,R,a,h,he,fun _ ht => (hs ht).1,U,fun _ ht => (hs ht).2⟩,mem_ball_self hR⟩

theorem solve (C : Cell P A) (hb : AnalyticOnNhd ℂ B (punctured P)) (E : Mat r) :
    ∃ F : ℂ → Mat r, (∀ t ∈ C.disk, SolvesAt A B F t) ∧ F C.a = E := by
  let D := fun t => (C.U t)⁻¹ * B t * C.U t
  have hd : DifferentiableOn ℂ D C.disk := by
    intro t ht
    have hu := C.fund t ht
    exact (((inverse_derivative hu.2 hu.1).differentiableAt.mul
      (hb t (C.avoids ht)).differentiableAt).mul hu.2.differentiableAt).differentiableWithinAt
  obtain ⟨G,hG⟩ := hd.isExactOn_ball
  let N := (C.U C.a)⁻¹ * E * C.U C.a
  let W := fun t => C.U t * (G t - G C.a + N)
  refine ⟨fun t => W t * (C.U t)⁻¹,fun t ht => ?_,?_⟩
  · have hu := C.fund t ht
    have hj : JetAt A B (fun t => (C.U t,W t)) t := by
      refine ⟨hu,(hu.2.fun_mul (((hG t ht).sub_const _).add_const _)).congr_deriv ?_⟩
      simp only [W,D,mul_assoc,(C.U t).mul_nonsing_inv_cancel_left _ (isUnit_iff_ne_zero.mpr hu.1)]
    exact hj.solves
  have h := isUnit_iff_ne_zero.mpr (C.fund C.a C.mem).1
  simp only [W,N,sub_self,zero_add,mul_assoc,(C.U C.a).mul_nonsing_inv h,mul_one,
    (C.U C.a).mul_nonsing_inv_cancel_left _ h]

end Cell
end
end ZilberPink.Fuchsian.Infinitesimal.TraceEvidence
