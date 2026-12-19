import ZilberPink.LiftWallLimit
import ZilberPink.LiftWallBasis

/-!
# Restricting a horizontal pencil to a wall with trivial monodromy

The remaining monodromies act on the chosen splitting matrices
by exact equality. The limit is stated on Hodge projections.
-/

namespace ZilberPink.Coordinates

open Set Function Filter ComplexGerms WeightEstimate PuncturedLine HorizontalExtension
open scoped Matrix.Norms.Elementwise Topology
noncomputable section

variable {d r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

namespace JointCusp

open HodgeMinors HalfplaneProduct
variable {H : Vec (d+1) × Vec 0 → Mat r} {T : Fin (d+1) → Mat r}

open Wall

theorem Pencils.exists_wall (h : Pencils w a Q H T) (h₀ : T 0 = 1) :
    ∃ K : Vec d × Vec 0 → Mat r, Pencils w a Q K (fun i => T i.succ) ∧
      ∀ z ∈ upper d, Tendsto (fun y : ℝ => parts a (H (Fin.cons ((y:ℂ)*Complex.I) z,0)))
        atTop (𝓝 (parts a (K (z,0)))) := by
  obtain ⟨B,hB⟩ := h.exists_wall_splitting h₀
  let F := fun z => Wall.basis a (B z) (sample H z)
  have hF (z) (hz : z ∈ upper d) : Polarized w a Q (F z) ∧ parts a (F z) = parts a (B z) :=
    basis_spec (hB z hz).1.1 (fun _ hy => h.polarized_sample hz hy) (hB z hz).2
  have hm (z) (hz : z ∈ upper d) : MarkedSource w a Q F z := by
    apply (hB z hz).1.of_steps (hF z hz).1
    filter_upwards [(isOpen_upper _).mem_nhds hz] with t ht
    exact steps_eq_of_parts (hB t ht).1.1.basis (hF t ht).1.basis (hF t ht).2.symm
  have he (z) (hz : z ∈ upper d) (i : Fin d) : F (z + Pi.single i 1) = T i.succ * F z := by
    have hz' := shift_mem hz i Complex.one_im
    have hd : (T i.succ).det ≠ 0 := by
      have ht := (h.polarized_sample hz' (y := 1) zero_lt_one).basis
      rw [h.shift_sample hz i zero_lt_one,Matrix.det_mul] at ht
      exact left_ne_zero_of_mul ht
    exact basis_mul hd (fun _ hy => h.shift_sample hz i hy) (hB z hz).2 (hB _ hz').2
      (height_good (hB z hz).1.1 (fun _ hy => h.polarized_sample hz hy) (hB z hz).2).1
  refine ⟨F ∘ Prod.fst,⟨fun u hu => (hm u.1 hu.1).comp analyticAt_fst,fun u hu => he _ hu.1,
    fun i => h.real i.succ,fun i => h.isometry i.succ⟩,fun z hz => ?_⟩
  change Tendsto _ atTop (𝓝 (parts a (F z)))
  rw [(hF z hz).2]
  exact (hB z hz).2

end JointCusp
end
end ZilberPink.Coordinates
